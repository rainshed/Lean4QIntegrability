"""Flip and hopping controls on legal configurations of the shortest ring."""

from ...target import FIELDS

DEFINITION = "hamiltonian"
BLIND_CONTROL = "flipSign"
RING = "Chain.translationSum .periodic (show 4 ≤ L by omega) density"
CUT = RING.replace(".periodic", ".openFree")
VARIANTS = {
    "flipSign": ("(p.a : ℂ)", "(-(p.a : ℂ))"),
    "hoppingDouble": ("((p.k : ℂ) / 2)", "(p.k : ℂ)"),
    "separationThreeDropped": ("(p.w : ℂ)", "(0 : ℂ)"),
    "wrapDropped": (RING, CUT),
}


def probe(**couplings):
    return {"n": 6, "boundary": "periodic", "parameters": dict.fromkeys(FIELDS, 0) | couplings}


CASES = {
    "flipSign": (probe(a=1), "100000", "000000", 1, -1),
    "hoppingDouble": (probe(k=1), "000001", "100000", 1, 2),
    "separationThreeDropped": (probe(w=1), "100100", "100100", 2, 0),
    "wrapDropped": (probe(k=1), "000001", "100000", 1, 0),
}
