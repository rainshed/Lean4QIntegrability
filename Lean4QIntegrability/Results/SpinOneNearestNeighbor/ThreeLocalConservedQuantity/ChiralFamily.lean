module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralAngles
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralCurrent
public import Lean4QIntegrability.Criteria.ThreeLocalConservedQuantity.Basic
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# An exact-range-three conserved charge on the entire chiral Potts subdomain
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Clock (cycle act up down)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix
open Super (x xsq fp fm middle mark apply_cycle ud du uu dd cycle_comm)

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ThreeLocalConservedQuantity (Satisfies)

theorem three (p₀ : Parameters) (hp : chiralPotts p₀) :
    Satisfies (periodic.family p₀) := by
  obtain ⟨t, l, u, y, nt, hl, ang, hk, hv⟩ := hp
  let r := -(2 * t * l / Real.sqrt 3)
  let f := weight (-2 * t * Real.sin (u / 3)) (scale t * Real.cos (u / 3))
  let a : ℂ := ↑(scale t * Real.cos u)
  let d : ℂ := (scale t : ℂ) ^ 2
  let b := right r y
  let c := left r y
  have rn : r ≠ 0 := neg_ne_zero.mpr (div_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) nt) hl.ne') (by positivity))
  have nb : b ≠ 0 := by
    have v : b * c ≠ 0 := by
      rw [show b * c = (r : ℂ) ^ 2 from norm r y]
      exact pow_ne_zero _ (by exact_mod_cast rn)
    exact left_ne_zero_of_mul v
  have nd : d ≠ 0 := pow_ne_zero _ (by exact_mod_cast scale_ne nt)
  have f₁ : Roots f a d := trig_roots t u
  have pa : a = ↑(-r * Real.cos y) := by
    unfold a scale r
    rw [ang]
    push_cast
    ring
  have eq : b ^ 3 + c ^ 3 + 2 * a * b * c = 0 := by rw [pa]; exact condition r y
  obtain ⟨k, dk⟩ := dual eq nb
  refine ⟨6, le_rfl, fun N hN room => ?_⟩
  have sz : 2 ≤ N := hN
  have bounds := precise (c := c) f₁ nd nb room
  refine ⟨current b c f a d sz, current_h (conjugate r y) (field_star _ _) (by exact Complex.conj_ofReal _)
    (by simp [d]) sz, ⟨bounds.1,?_⟩, bounds.2⟩
  change Commute (hamiltonian .periodic p₀ N) _
  rw [ham p₀ hk hv (by omega)]
  exact global_commute b c f (by omega : 4 ≤ N) f₁ dk

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
