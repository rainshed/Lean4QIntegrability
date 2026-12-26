"""Independent GPT assessment. Only the review operator runs Codex, never CI."""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

from model_review.evaluate import require, words
from model_review.gate import is_draft
from model_review.packet import digest
from model_review.signatures import canonical
from review_sections import scope

from .packet import CATALOGS, HERE, REVIEWED, binding, document, key_of, previous

MODEL = "gpt-6.3-astra"
EFFORT = "max"
PROMPT = HERE / "admission.md"
TOPICS = (
    "形式化",
    "适用范围",
    "文献应用",
    "判据关系",
    "假设的必要性",
    "代表性案例",
    "收录价值",
)
OPTIONS = (
    "按当前表述收录",
    "修改后收录",
    "推广后收录",
    "与已有判据合并",
    "作为知识库定理收录",
    "暂缓收录",
    "不建议收录",
)


def fields(**parts):
    return {
        "type": "object",
        "properties": parts,
        "required": list(parts),
        "additionalProperties": False,
    }


TEXT = {"type": "string"}
TOPIC = fields(conclusion=TEXT, suggestion=TEXT, analysis=TEXT)
SCHEMA = fields(
    summary=TEXT,
    decisions=TEXT,
    topics=fields(**dict.fromkeys(TOPICS, TOPIC)),
    recommendation={"type": "string", "enum": list(OPTIONS)},
    reason=TEXT,
)


def validate(value, schema=SCHEMA):
    """Recheck structured output before signing and when showing a receipt."""
    if schema["type"] == "object":
        require(
            isinstance(value, dict) and value.keys() == schema["properties"].keys(),
            "收录评估缺项或字段不符",
        )
        for key, child in schema["properties"].items():
            validate(value[key], child)
    else:
        require(words(value), "收录评估包含空白回答")
        if "enum" in schema:
            require(value in schema["enum"], "收录建议无效")


def validate_report(report):
    validate(report)
    require(len(report["summary"]) <= 300, "收录评估摘要请限制在 300 字以内")


def context(root, base, name):
    """Only send selected public material, never the checkout or other reviews."""
    root = root.resolve()
    path = document(root, name)
    require((root / path).resolve() == root / path, "判据不能是符号链接")
    source = (root / path).read_text()
    require(not is_draft(source), "判据草稿无需收录评估")
    _, before = previous(root, base, name, key_of(source))
    data = {
        "本次判据": path,
        "本次表述": source,
        "原表述": before,
    }
    guides = [
        f"catalog/criteria/{name}.zh.md",
        "CONTRIBUTING.zh.md",
        *CATALOGS,
        "catalog/models/INDEX.md",
        "catalog/references/references.bib",
        "catalog/knowledge/README.md",
        "Lean4QIntegrability/Core/Catalog/Basic.lean",
        "Lean4QIntegrability/Core/Lattice/Chain.lean",
        "Lean4QIntegrability/Core/Lattice/Family.lean",
        "Lean4QIntegrability/Core/Lattice/Locality.lean",
        "Lean4QIntegrability/Core/Physical/Family.lean",
        "Lean4QIntegrability/Core/Physical/Compression.lean",
        "Lean4QIntegrability/Core/Physical/Locality.lean",
    ]
    for pattern in [
        *guides,
        "catalog/criteria/*.md",
        "Lean4QIntegrability/Criteria/*/Basic.lean",
    ]:
        for p in sorted(root.glob(pattern)):
            rel = p.relative_to(root).as_posix()
            if rel == path or ("*" in pattern and rel.endswith(".zh.md")):
                continue
            require(p.resolve() == p and p.is_file(), f"收录材料须是普通文件：{rel}")
            data[rel] = p.read_text()
    return data


def generate(root, base, name):
    require(not os.getenv("GITHUB_ACTIONS"), "收录评估只能由复核运行者在 CI 外运行")
    materials = context(root, base, name)
    identity = binding(root, name)
    require(
        (root / document(root, name)).read_text() == materials["本次表述"],
        "评估期间判据发生变化，请重新评估",
    )
    prompt = PROMPT.read_text()
    with tempfile.TemporaryDirectory() as directory:
        schema = Path(directory, "schema.json")
        output = Path(directory, "response.json")
        schema.write_text(json.dumps(SCHEMA, ensure_ascii=False))
        command = [
            "codex",
            "--search",
            "--ask-for-approval",
            "never",
            "exec",
            "--ephemeral",
            "--skip-git-repo-check",
            "--ignore-user-config",
            "--ignore-rules",
            "--sandbox",
            "read-only",
            "--disable",
            "apps",
            "--disable",
            "hooks",
            "--disable",
            "shell_tool",
            "--disable",
            "unified_exec",
            "--disable",
            "multi_agent",
            "--model",
            MODEL,
            "-c",
            f'model_reasoning_effort="{EFFORT}"',
            "--output-schema",
            str(schema),
            "--output-last-message",
            str(output),
            "--json",
            "-",
        ]
        env = {
            key: os.environ[key]
            for key in (
                "PATH",
                "HOME",
                "CODEX_HOME",
                "LANG",
                "TMPDIR",
                "USER",
                "OPENAI_API_KEY",
            )
            if key in os.environ
        }
        proc = subprocess.run(
            command,
            cwd=directory,
            env=env,
            check=True,
            text=True,
            input=prompt + "\n" + json.dumps(materials, ensure_ascii=False),
            stdout=subprocess.PIPE,
            timeout=3600,
        )
        events = [json.loads(line) for line in proc.stdout.splitlines() if line.strip()]
        session = next(
            (e["thread_id"] for e in events if e["type"] == "thread.started"), None
        )
        require(words(session), "Codex 没有返回独立会话 ID")
        searches = sum(
            e["type"] == "item.completed" and e["item"]["type"] == "web_search"
            for e in events
        )
        result = json.loads(output.read_text())
    validate_report(result)
    require(searches, "没有联网检索记录，请核对 Codex 的联网搜索设置后重试")
    require(identity == binding(root, name), "评估期间判据发生变化，请重新评估")
    before = materials["原表述"]
    return {
        "name": name,
        "model": MODEL,
        "effort": EFFORT,
        "session": session,
        "searches": searches,
        "prompt": digest(prompt.encode()),
        "subject": subject(
            identity, scope(before, REVIEWED) if before is not None else None
        ),
        "report": result,
    }


def subject(identity, before):
    """Bind the comparison to the previous text as well as the current criterion."""
    return digest(canonical({"binding": identity, "previous": before}))


def verify(name, payload, *, current):
    """The assessment is required on a new or revised specification only.

    Existing signatures outlive a change of the model or the admission prompt.
    The model's recommendation never enters the mathematical verdict.
    """
    value = payload.get("admission")
    require(
        isinstance(value, dict), "缺少判据收录评估，请由维护者运行 assess 并重新签发"
    )
    require(
        value["name"] == name
        and value["subject"]
        == subject(payload["binding"], payload["impact"]["previous"]),
        "收录评估对应的判据或原表述已变化",
    )
    require(
        words(value["session"])
        and value["session"]
        not in {
            payload["audit"]["session"],
            *(r["payload"]["session"] for r in payload["freezes"]),
        },
        "收录评估须使用独立会话",
    )
    require(
        type(value["searches"]) is int and value["searches"] > 0, "缺少联网检索记录"
    )
    require(
        all(words(value.get(k)) for k in ("model", "effort", "prompt")),
        "缺少评估运行记录",
    )
    if current:
        require(
            value["model"] == MODEL and value["effort"] == EFFORT,
            f"请使用 {MODEL} 的 {EFFORT} 推理强度进行收录评估",
        )
        require(value["prompt"] == digest(PROMPT.read_bytes()), "收录评估提示词已变化")
    validate_report(value["report"])
    return value


def safe(text):
    """Keep mathematical Markdown, suppress HTML, inline images and mentions."""
    text = re.sub(r"<(?=[/!?a-zA-Z])", "&lt;", text)
    return text.replace("@", "＠").replace("![", "！[")


def cell(text):
    return " ".join(safe(text).splitlines()).replace("|", r"\|")


def markdown(value, *, details=True):
    """Use the same Chinese report for local preview and the PR comment."""
    report = value["report"]
    rows = [
        f"### 判据收录评估 · `{value['name']}`",
        "",
        f"**{report['recommendation']}** · `{value['model']}` · `{value['effort']}`",
        "",
        "模型建议仅供参考，由维护者决定是否合并。",
        "",
        safe(report["summary"]),
        "",
        "| 评估项目 | 结论 | 建议 |",
        "| --- | --- | --- |",
    ]
    for topic in TOPICS:
        row = report["topics"][topic]
        rows.append(
            f"| {topic} | {cell(row['conclusion'])} | {cell(row['suggestion'])} |"
        )
    rows += ["", "#### 需要维护者决定的问题", "", safe(report["decisions"])]
    if details:
        rows += ["", "<details><summary>详细评估与文献依据</summary>", ""]
        for topic in TOPICS:
            rows += [f"#### {topic}", "", safe(report["topics"][topic]["analysis"]), ""]
        rows.append("</details>")
    rows += [
        "",
        f"#### 最终建议 · {report['recommendation']}",
        "",
        safe(report["reason"]),
    ]
    return "\n".join(rows)
