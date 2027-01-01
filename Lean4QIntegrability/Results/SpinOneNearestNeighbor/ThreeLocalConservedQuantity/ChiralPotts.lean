module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ThreeLocalConservedQuantity
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralFamily
import all Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Periodic
import Mathlib.Tactic.NormNum

/-!
# Nonempty parameters and the nonzero strict interaction
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond)
open Lean4QIntegrability.HokkyoNonintegrability (translationInvariant_sum)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Clock (cycle act up down)

theorem clock_nonempty : ∃ p : Parameters, chiralPotts p := by
  let k := (-(2 * 1 * 1 / Real.sqrt 3)) •
      (Real.cos (0 / 3) • clockSymm + Real.sin (0 / 3) • clockSkew)
  let v := diagonalField (-2 * 1 * Real.sin (0 / 3)) (2 * 1 / Real.sqrt 3 * Real.cos (0 / 3))
  exact ⟨⟨k, v⟩, 1, 1, 0, 0, one_ne_zero, zero_lt_one, by simp, rfl, rfl⟩

theorem clock_nonzero {p₀ : Parameters} (hp : chiralPotts p₀) : bondDensity p₀ ≠ 0 := by
  obtain ⟨t, l, u, y, nt, hl, -, hk, hv⟩ := hp
  let r := -(2 * t * l / Real.sqrt 3)
  have rn : r ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) nt) hl.ne') (by positivity))
  have nz : right r y * left r y ≠ 0 := by
    rw [Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral.norm]
    exact pow_ne_zero _ (by exact_mod_cast rn)
  have nb := left_ne_zero_of_mul nz
  intro zero
  have t₁ := congrArg (fun (X : Op (Fin 3) (Fin 2)) => X ![2, 0] ![1, 1]) (physical p₀ hk hv)
  change splitBond p₀ ![2, 0] ![1, 1] = _ at t₁
  simp [splitBond, zero, h, V, K, cycle, act, up, down, Op.site, Op.tensor_apply,
    Fin.prod_univ_two] at t₁
  exact nb t₁.symm

theorem clock_scope (p₀ : Parameters) (hp : chiralPotts p₀) :
    Lean4QIntegrability.ThreeLocalConservedQuantity.Applicable (periodic.family p₀) := by
  refine ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩, ?_,
    canonDensity p₀, bondDensity p₀, canonDensity_isBondDensity p₀,
    isStrictPart_canonDensity p₀, clock_nonzero hp⟩
  intro N hN
  refine ⟨hamiltonian_isHermitian .periodic p₀ N, ?_⟩
  rw [← (canonDensity_isBondDensity p₀).2 N hN (show 2 ≤ N from hN)]
  exact translationInvariant_sum _ _

public theorem periodicChiralPotts :
    Tasks.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.periodic.chiralPotts where
  nonempty := clock_nonempty
  applicable := clock_scope
  satisfies := Chiral.three

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity
