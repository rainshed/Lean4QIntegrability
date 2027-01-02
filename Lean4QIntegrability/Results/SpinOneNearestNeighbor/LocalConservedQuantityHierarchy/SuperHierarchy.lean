module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.SuperintegrablePotts
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperFamily
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas

/-!
# A commuting hierarchy for the superintegrable chiral clock chain

The normalized Dolan–Grady pair supplies the reflection sequence.
For every positive index the corresponding charge has exact range
that index plus two on all sufficiently long rings.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinOneNearestNeighbor

public theorem periodicSuperintegrablePotts :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.superintegrablePotts where
  nonempty := ⟨⟨(-(1 : ℝ) * 1) • (clockSymm + (1 / Real.sqrt 3) • clockSkew),
    diagonalField (-1) 1⟩, 1, 1, one_ne_zero, zero_lt_one, rfl, rfl⟩
  applicable p _ := ⟨show 2 ≤ 3 by decide,
    fun k => ⟨max k 2, show 2 ≤ max k 2 from le_max_right _ _, le_max_left _ _⟩,
    fun N _ => hamiltonian_isHermitian .periodic p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies := Onsager.Super.hierarchy

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
