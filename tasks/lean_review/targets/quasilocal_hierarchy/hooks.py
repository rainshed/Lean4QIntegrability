"""Physical embedding and variance controls for the quasilocal hierarchy."""

import re
from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent
GROUP = """
    ∃ Q : Fin (n + 1) → H.OperatorFamily, ∃ B : ℕ,
      (∀ a L hL, (Q a L hL).IsHermitian) ∧
      Q 0 = H.hamiltonian ∧
      (∀ a, H.QL (Q a)) ∧
      """
COMMUTES = "∀ L (hL : L ∈ H.sizes), B ≤ L → ∀ a b, Commute (Q a L hL) (Q b L hL)"
WITHOUT_INDEPENDENCE = GROUP + COMMUTES
WITH_COMMUTATION = GROUP + "(" + COMMUTES + ") ∧"
AUDIT_EDITS = {
    "all_lengths": WITH_COMMUTATION + """
      H.Independent Q ∧
      ∀ a L hL, H.translationAverage L hL (H.centeredPerSite (Q a) L hL) =
        H.centeredPerSite (Q a) L hL""",
    "common_limit": WITH_COMMUTATION + """
      ∃ c : ℝ, 0 < c ∧ ∀ v : Fin (n + 1) → ℝ, v ≠ 0 →
        Filter.Tendsto (H.variancePerSite (H.realCombination Q v)) H.lengthFilter (nhds c)""",
    "energy_scope": WITH_COMMUTATION + """
      ∀ v : Fin (n + 1) → ℝ, (∃ a, a ≠ 0 ∧ v a ≠ 0) →
        H.PositiveVariance (H.realCombination Q v)""",
}
EDITS = {
    "drop_identity": ("Applicable", " ∧ IdentityOnFull H L hL", ""),
    "plain_basis": (
        "IdentityOnFull", "    H.J L hL =",
        "    H.labels L hL = .full ∧ H.J L hL =",
    ),
    "drop_independence": ("Satisfies", " H.Charges n", WITHOUT_INDEPENDENCE),
    "all_counts": ("Satisfies", "1 ≤ n → H.Charges n", "H.Charges n"),
    **{key: ("Satisfies", " H.Charges n", body) for key, body in AUDIT_EDITS.items()},
}
BASELINES = {
    "drop_identity": "nonidentityOutside",
    "plain_basis": "mixedScope",
    "drop_independence": "mixedFails",
    "all_counts": "allCounts",
    "all_lengths": "changedPasses",
    "common_limit": "qutritPasses",
    "energy_scope": "scalarCandidate",
}


def template(name, boundary):
    return FOLDER / "boundaries" / boundary / "Checks.lean"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    source = patch_definition(module_source(module), *EDITS[variant], variant)
    if variant == "energy_scope":
        source = patch_definition(
            source, "Applicable", "  (∀ M : ℕ",
            "  H.PositiveVariance H.hamiltonian ∧\n  (∀ M : ℕ", variant,
        )
    return {module: source}


def proof_source(body, audit=False):
    fixtures = (FOLDER / ("Audit.lean" if audit else "Fixtures.lean")).read_text()
    return (fixtures + "\nnamespace ReviewChecks\nnoncomputable section\n"
            + body + "\nend\nend ReviewChecks\n")


def baseline_proofs(name, boundary):
    return [
        proof_source((FOLDER / "Baseline.lean.in").read_text()),
        "import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Qutrit.Hierarchy\n"
        + proof_source((FOLDER / "AuditBaseline.lean.in").read_text(), audit=True),
    ]


def controls(name, boundary):
    pieces = re.split(r"^--! (\w+)\n", (FOLDER / "Mutations.lean.in").read_text(), flags=re.MULTILINE)
    bodies = dict(zip(pieces[1::2], pieces[2::2], strict=True))
    return {
        variant: {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": BASELINES[variant],
            "result": "equivalent" if variant == "all_counts" else "caught",
            "axioms": prove(
                name, proof_source(bodies[variant], variant in AUDIT_EDITS), variant, boundary,
            ),
        }
        for variant in EDITS
    }


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["property"]["same_structure"], "The independence control was missed")
    candidate = run.audit["candidate"]
    plan = run.plan.get("candidate", {})
    theorems = plan.get("theorems", [])
    return {
        "blind_control": structure,
        "candidate": {
            "input": candidate,
            "witness": theorems if fingerprint(candidate) == plan.get("sha256") and all(
                t in run.result["kernel"]["axioms"] for t in theorems
            ) else [],
        },
    }
