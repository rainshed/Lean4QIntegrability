module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsAction
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# A two-step filtration at the left edge
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

variable {m : ℕ}

theorem passive_bracket {X Y : Endo (m + 2)} (x : Passive X) (y : Passive Y) :
    Passive ⁅X, Y⁆ := by
  unfold Passive
  rw [Ring.lie_def, map_sub, map_mul, map_mul]
  exact (Commute.mul_right x y).sub_right (Commute.mul_right y x)

theorem passive_sum {α : Type} (s : Finset α) (f : α → Endo (m + 2))
    (h : ∀ i ∈ s, Passive (f i)) : Passive (∑ i ∈ s, f i) := by
  unfold Passive
  rw [map_sum]
  exact Commute.sum_right _ _ _ h

theorem f_passive (A : Bond) (h : Passive (front m A)) :
    Commute (C (front (m + 1) K)) (PowerSeries.map (tail (m + 2)) (F m A)) := by
  apply commutes_C.mpr
  intro i
  rw [coeff_map]
  rcases i with _|_|i
  · rw [f0, map_one]; exact Commute.one_right _
  · rw [f1]; exact centered_pass h
  · rw [f2, map_zero]; exact Commute.zero_right _

theorem action_passive {X : Endo (m + 2)} (h : Passive X) (i : ℕ) :
    Passive (coeff i (action X)) := by
  have hw := half_intertwine X h
  let e := tail (m + 3)
  have u : coeff 0 (PowerSeries.map e (half (m + 1))) = 1 := by
    rw [coeff_map, half0, map_one]
  have t := congrArg (PowerSeries.map e) hw
  rw [map_mul, map_mul, map_C] at t
  have a : Commute (C (front (m + 2) K)) (PowerSeries.map e (half (m + 1))) := by
    rw [half, map_mul]
    exact (f_passive K (frontK _)).mul_right (f_passive R (frontR _))
  have b := comm_of_intertwine u t a (commute_tail K X) i
  rw [coeff_map] at b
  exact b

theorem action_first (X : Endo (m + 2)) : coeff 1 (action X) =
    ⁅front (m + 1) K, tail (m + 2) X⁆ + ⁅front (m + 1) K, tail (m + 2) X⁆ +
      ⁅front (m + 1) R, tail (m + 2) X⁆ := by
  rw [step_one (gate0 _) (intertwine X), gate, coeff_map, B1]
  have e : H = K + K + L + R + (-2 * (3 : ℂ)) • (1 : Bond) := rfl
  rw [e, map_add, map_add, map_add, map_add, add_lie, add_lie, add_lie, add_lie,
    (skipL X).lie_eq, add_zero]
  have q : Commute (front (m + 1) ((-2 * (3 : ℂ)) • (1 : Bond))) (tail (m + 2) X) := by
    change Commute (Op.embed _ _) _
    rw [Op.embed_smul, Op.embed_one]
    exact (Commute.one_left _).smul_left _
  rw [q.lie_eq, add_zero]

theorem first_passive (X : Endo (m + 2)) : Passive (coeff 1 (action X)) := by
  rw [action_first]
  have u := passive_tail X
  have v := passive_bracket (frontK _) u
  exact passive_add (passive_add v v) (passive_bracket (frontR _) u)

theorem action_first_tail {X : Endo (m + 2)} (h : Passive X) :
    coeff 1 (action X) = tail (m + 2) ⁅front m L, X⁆ := by
  rw [action_first, Commute.lie_eq h, zero_add, zero_add, right_tail]
  simp only [Ring.lie_def, map_sub, map_mul]

theorem second_active {X : Endo (m + 2)} (h : Passive X) :
    ∃ T, coeff 2 (action X) = ⁅front (m + 1) K, tail (m + 2) ⁅front m L, X⁆⁆ + tail (m + 2) T := by
  let u := front (m + 1) (centered K 3)
  let v := front (m + 1) (centered R 3)
  let t := tail (m + 2) X
  let Z := ⁅front m L, X⁆
  have u0 : Commute u t := centered_comm h
  have e₁ : coeff 1 (half (m + 1)) = v + u := by
    rw [half, coeff1, f0, f0, f1, f1, one_mul, mul_one]
  have e₂ : coeff 2 (half (m + 1)) = u * v := by
    rw [half, coeff2, f2 _ _ 0, f2 _ _ 0, zero_mul, mul_zero, zero_add, add_zero, f1, f1]
  have g : coeff 2 (action X) = ⁅u, ⁅v, t⁆⁆ - ⁅v, t⁆ * v := by
    rw [step_two (half0 _) (half_intertwine X h), e₁, e₂]
    change ⁅u * v, t⁆ - ⁅v + u, t⁆ * (v + u) = _
    rw [add_lie, u0.lie_eq, add_zero]
    simp only [Ring.lie_def, mul_add, sub_mul, mul_sub, ← mul_assoc, u0.symm.eq]
    abel
  have v0 : v = tail (m + 2) (front m (centered L 3)) := by
    have s (a : ℂ) : tail (m + 2) (a • (1 : Endo (m + 2))) = a • (1 : Endo (m + 3)) := by
      change Op.embed _ _ = _
      rw [Op.embed_smul, Op.embed_one]
    rw [show v = _ from front_centered _ _, front_centered, right_tail, map_add, s]
  have vt : ⁅v, t⁆ = tail (m + 2) Z := by
    have a := step_one (half0 _) (half_intertwine X h)
    rw [e₁, action_first_tail h, add_lie, u0.lie_eq, add_zero] at a
    exact a.symm
  refine ⟨-(Z * front m (centered L 3)), ?_⟩
  rw [g, vt, v0, map_neg, map_mul]
  have c : Commute ((-(3 / 2 : ℂ)) • (1 : Endo (m + 3))) (tail (m + 2) Z) :=
    (Commute.one_left _).smul_left _
  rw [show u = _ from front_centered _ _, add_lie, c.lie_eq, add_zero, sub_eq_add_neg]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
