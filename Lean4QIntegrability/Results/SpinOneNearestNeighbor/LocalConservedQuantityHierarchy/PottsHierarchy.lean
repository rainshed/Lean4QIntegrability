module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.Potts
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsFamily
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas

/-!
# A commuting hierarchy for the self-dual three-state Potts chain

Every positive order in the hierarchy uses the coefficient of twice
that order in the logarithmic derivative of the transfer matrix.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinOneNearestNeighbor

public theorem periodicPotts :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.potts where
  nonempty := ⟨⟨(-1 : ℝ) • clockSymm, diagonalField 0 1⟩, 1, one_ne_zero, rfl, rfl⟩
  applicable p _ := ⟨show 2 ≤ 3 by decide,
    fun k => ⟨max k 2, show 2 ≤ max k 2 from le_max_right _ _, le_max_left _ _⟩,
    fun N _ => hamiltonian_isHermitian .periodic p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies := Train.Potts.hierarchy

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
