module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperClock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The physical Hamiltonian has the normalized Onsager generators
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Lean4QIntegrability.SpinOneNearestNeighbor
open Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond splitBond_generates split_entry)
open Clock (cycle up down act)

set_option maxHeartbeats 2400000 in
-- Compare all 81 matrix entries after expanding the spin generators.
theorem physical (p : Parameters) {t l : ℝ}
    (hk : p.K = (-t * l) • (clockSymm + (1 / Real.sqrt 3) • clockSkew))
    (hv : p.v = diagonalField (-t) t) :
    splitBond p = (6 * (t : ℂ)) • ((1 / 2 : ℂ) • h + (l : ℂ) • K) := by
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext s u
  rw [split_entry, hk, hv, bondCoeff_rows, spinEntry_table]
  simp only [h, V, K, field, cycle, act, Op.site, Op.tensor_apply,
    Fin.prod_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = r
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, clockSymm, clockSkew, clockP, clockQ, Matrix.vecMulVec,
      diagonalField, Matrix.smul_apply, spinAmplitude_inv, div_eq_mul_inv] <;>
    fin_cases k <;> fin_cases r <;>
    norm_num [up, down, weight, b, c, x, Matrix.vecHead, Matrix.vecTail, spinAmplitude_inv, div_eq_mul_inv] <;>
    ring_nf <;> norm_num [sq, Complex.I_sq] <;> ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
