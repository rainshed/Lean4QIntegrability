module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainLeading
import Mathlib.Tactic.Abel

/-!
# Coefficients of a conjugation by a regular formal series
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

section
variable {R : Type} [Ring R]

theorem sandwich_coeff (A X B : PowerSeries R) (n : ℕ) :
    coeff n (A * X * B) = ∑ p ∈ Finset.antidiagonal n,
        coeff p.1 (A * C (coeff p.2 X) * B) := by
  induction n generalizing X with
  | zero =>
    simp only [antizero, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_C]
  | succ n ih =>
    let Y := PowerSeries.mk (fun j => coeff (j + 1) X)
    have g : X = Y * PowerSeries.X + C (coeff 0 X) := by
      apply PowerSeries.ext
      rintro (_ | j)
      · rw [map_add, coeff_zero_mul_X, coeff_zero_C, zero_add]
      · simp [coeff_succ_mul_X, Y]
    conv_lhs => rw [g, mul_add, add_mul, ← mul_assoc A Y, mul_assoc (A*Y),
      (commute_X B).symm.eq, ← mul_assoc, map_add, coeff_succ_mul_X, ih Y]
    rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Y, coeff_mk]
    exact add_comm _ _

theorem coeff0 (A B : PowerSeries R) :
    coeff 0 (A*B) = coeff 0 A * coeff 0 B := by
  rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
    coeff_zero_eq_constantCoeff_apply, map_mul]

theorem coeff1 (A B : PowerSeries R) :
    coeff 1 (A*B) = coeff 0 A * coeff 1 B + coeff 1 A * coeff 0 B := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, antizero, Finset.sum_singleton]

theorem coeff2 (A B : PowerSeries R) :
    coeff 2 (A*B) = coeff 0 A * coeff 2 B +
      (coeff 1 A * coeff 1 B + coeff 2 A * coeff 0 B) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    antizero, Finset.sum_singleton]

theorem commutes_C {A : PowerSeries R} {a : R} :
    Commute (C a) A ↔ ∀ i, Commute a (coeff i A) := by
  constructor
  · intro h i
    have g := congrArg (coeff i) h.eq
    rwa [coeff_C_mul, coeff_mul_C] at g
  · intro h
    apply PowerSeries.ext
    intro i
    rw [coeff_C_mul, coeff_mul_C, (h i).eq]

theorem cancel_normalized {A X Y : PowerSeries R} (ha : coeff 0 A = 1)
    (eq : X * A = Y * A) : X = Y := by
  have h : constantCoeff A = (↑(1 : Rˣ) : R) := (coeff_zero_eq_constantCoeff_apply A).symm.trans ha
  have g := congrArg (fun z => z * invOfUnit A 1) eq
  simpa only [mul_assoc, mul_invOfUnit A 1 h, mul_one] using g

theorem comm_of_intertwine {A Y : PowerSeries R} {x w : R} (h : coeff 0 A = 1)
    (e : Y * A = A * C x) (a : Commute (C w) A) (b : Commute w x) :
    ∀ i, Commute w (coeff i Y) := by
  apply commutes_C.mp
  have bw : Commute (C w) (C x) := b.map _
  apply cancel_normalized h
  rw [mul_assoc, e, a.right_comm, e, mul_assoc, bw.symm.eq, ← mul_assoc, a.eq, mul_assoc]

theorem step_one {A Y : PowerSeries R} {x : R} (h : coeff 0 A = 1)
    (e : Y * A = A * C x) : coeff 1 Y = ⁅coeff 1 A, x⁆ := by
  have z := congrArg (coeff 0) e
  rw [coeff0, coeff_mul_C, h, mul_one, one_mul] at z
  have u := congrArg (coeff 1) e
  rw [coeff1, coeff_mul_C, z, h, mul_one] at u
  rw [Ring.lie_def, eq_sub_iff_add_eq, add_comm, u]

theorem step_two {A Y : PowerSeries R} {x : R} (h : coeff 0 A = 1)
    (e : Y * A = A * C x) :
    coeff 2 Y = ⁅coeff 2 A, x⁆ - ⁅coeff 1 A, x⁆ * coeff 1 A := by
  have z := congrArg (coeff 0) e
  rw [coeff0, coeff_mul_C, h, mul_one, one_mul] at z
  have u := congrArg (coeff 2) e
  rw [coeff2, coeff_mul_C, z, h, mul_one, step_one h e] at u
  rw [eq_sub_iff_add_eq, Ring.lie_def (coeff 2 A), eq_sub_iff_add_eq, ← u]
  abel
end

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
