"""Render a signed assessment from the exact PR commit without running PR code."""

import base64
import json
import re
import urllib.error

from model_review.signatures import authenticated
from review_sections import section_digests

from . import admission
from .gate import FOLDER, REVIEW
from .packet import REVIEWED

RECEIPT = re.compile(rf"{FOLDER}/([a-z][a-z0-9]*(?:_[a-z0-9]+)*)\.json")


def contents(call, repository, commit, path):
    data = call("GET", f"/repos/{repository}/contents/{path}", ref=commit)
    if data["type"] != "file" or data["encoding"] != "base64":
        raise ValueError("Expected a regular file with inline contents")
    return base64.b64decode(data["content"]).decode()


def reports(call, repository, commit, paths, obsolete):
    """Only show the operator's signed words about the page at this head.

    A page or receipt can be deleted, outdated or invalid. Its review job
    handles these cases. Never quote unverified data in a bot comment.
    """
    found = {}
    for path in sorted(set(paths or ())):
        match = RECEIPT.fullmatch(path)
        if not match:
            continue
        name = match[1]
        page = f"catalog/criteria/{name}.md"
        if name in obsolete or page not in paths:
            continue
        try:
            envelope = json.loads(contents(call, repository, commit, path))
            payload = authenticated(envelope, REVIEW)
            if payload["stage"] != "review" or "admission" not in payload:
                continue
            value = admission.verify(name, payload, current=True)
            source = contents(call, repository, commit, page)
            if section_digests(source, REVIEWED) == payload["binding"]["sections"]:
                found[path] = value
        except urllib.error.HTTPError as error:
            if error.code != 404:
                raise
        except (
            ValueError,
            KeyError,
            TypeError,
            IndexError,
            AttributeError,
            RecursionError,
        ):
            continue
    return found


def repository_links(text, site, commit):
    """Resolve the paths given to the assessor from the root of the reviewed tree."""
    return re.sub(
        r"\]\((?:\./)?((?:Lean4QIntegrability|catalog|docs|tasks)/(?:[\w-]+/)*"
        r"[\w-]+(?:\.[\w-]+)+(?:#[\w-]+)?)\)",
        lambda match: f"]({site}/blob/{commit}/{match[1]})",
        text,
    )


def append_reports(body, reviews, site, commit):
    """Leave a permanent link to the full report if the PR comment would overflow."""
    for path, value in reviews.items():
        link = f"[完整签名回执]({site}/blob/{commit}/{path})"
        for detailed in (True, False):
            text = repository_links(
                admission.markdown(value, details=detailed), site, commit
            )
            if len(body) + len(text) + len(link) < 62000:
                break
        else:
            report = value["report"]
            text = (
                f"### 判据收录评估 · `{value['name']}`\n\n"
                f"**{report['recommendation']}** · {admission.safe(report['summary'])}"
            )
        body += f"\n---\n\n{text}\n\n{link}\n"
    return body
