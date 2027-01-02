module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsGate
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsSandwich
import Mathlib.Tactic.Module

/-!
# Initial coefficients at the last bond
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

abbrev B := series P
abbrev D := series (dot P)
abbrev W := transport B D
abbrev H := Clock.start

theorem B0 : coeff 0 B = 1 := regularP

theorem lin_zero (A : Bond) : coeff 0 (series (linearGate A)) = 1 :=
  linear_regular _

theorem lin_higher (A : Bond) (n : ℕ) :
    coeff (n+2) (series (linearGate A)) = 0 := by
  ext s t
  simp [series, linearGate, pencil]

theorem B1 : coeff 1 B = H := by
  simp only [B, P, four, series_mul, coeff1, coeff0, lin_zero, linear_tangent, one_mul,
    mul_one, centered, H, Clock.start, TL.derivative, K, V]
  module

private theorem square {A : Bond} (h : A * A = (3 : ℂ) • A) :
    centered A 3 * centered A 3 = (9/4 : ℂ) • (1 : Bond) := by
  simp only [centered, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, h]
  module

theorem B2 : coeff 2 B + coeff 2 B = coeff 1 B * coeff 1 B + (-9 : ℂ) • (1 : Bond) := by
  have w : Commute (centered (Op.site V 0) 3) (centered (Op.site V 1) 3) := by
    exact (separate.add_left ((Commute.one_left _).smul_left (-(3 / 2 : ℂ)))).add_right
      ((Commute.one_right _).smul_right _)
  have s := square (A := K) (Clock.neighbors 0).bb
  have l := square (A := Op.site V 0) (Clock.neighbors 0).aa
  have r := square (A := Op.site V 1) (Clock.neighbors 1).aa
  simp only [B, P, four, series_mul, coeff0, coeff1, coeff2, lin_zero, linear_tangent,
    lin_higher _ 0, one_mul, mul_one, add_mul, mul_add, w.eq, s, l, r]
  module

theorem W0 : coeff 0 (W 0) = H := by
  rw [W, transport_zero B0, dot_zero]
  exact B1

theorem W1 : coeff 1 (W 0) = (-9 : ℂ) • (1 : Bond) := by
  have e : W 0 * B = D := transport_mul B0 D 0
  have a := congrArg (coeff 1) e
  have h : coeff 0 (W 0) = coeff 1 B := W0.trans B1.symm
  have d : coeff 1 D = coeff 2 B + coeff 2 B := by
    rw [D, ← diff_series, diff_coeff]
    exact two_smul ℕ _
  rw [coeff1, h, B0, mul_one, d, B2] at a
  exact add_left_cancel a

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
