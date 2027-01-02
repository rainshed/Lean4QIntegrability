module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsStart
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsSpatial

/-!
# One transport step as a finite convolution on coefficients
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

def F (m : ℕ) (A : Bond) : Series (m + 2) :=
  PowerSeries.map (front m) (series (linearGate (centered A 3)))

def gate (m : ℕ) := PowerSeries.map (front m) B

def half (m : ℕ) := F m K * F m R

def action {m : ℕ} (X : Endo (m + 2)) : Series (m + 3) :=
  gate (m + 1) * C (tail (m + 2) X) * PowerSeries.map (front (m + 1)) (invOfUnit B 1)

theorem f0 (m : ℕ) (A : Bond) : coeff 0 (F m A) = 1 := by
  rw [F, coeff_map, lin_zero, map_one]

theorem f1 (m : ℕ) (A : Bond) : coeff 1 (F m A) = front m (centered A 3) := by
  rw [F, coeff_map, linear_tangent]

theorem f2 (m : ℕ) (A : Bond) (n : ℕ) : coeff (n + 2) (F m A) = 0 := by
  rw [F, coeff_map, lin_higher, map_zero]

theorem f_comm {m : ℕ} {A : Bond} {X : Endo (m + 2)} (h : Commute (front m A) X) :
    Commute (F m A) (C X) := by
  symm
  apply commutes_C.mpr
  rintro (_ | _ | n)
  · rw [f0]; exact Commute.one_right _
  · rw [f1]; exact (centered_comm h).symm
  · rw [f2]; exact Commute.zero_right _

theorem f_commute (m : ℕ) : Commute (F m L) (F m R) := by
  have q : Commute (linearGate (centered L 3)) (linearGate (centered R 3)) := by
    apply Matrix.ext
    intro s t
    apply Polynomial.funext
    intro z
    change specialize (linearGate (centered L 3) * linearGate (centered R 3)) z s t =
      specialize (linearGate (centered R 3) * linearGate (centered L 3)) z s t
    rw [spec_mul, spec_mul, linear_eval, linear_eval]
    exact congrFun (congrFun (lin_commute separate z z).eq s) t
  unfold F
  apply Commute.map
  change _ * _ = _ * _
  rw [← series_mul, ← series_mul, q.eq]

theorem gate0 (m : ℕ) : coeff 0 (gate m) = 1 := by
  rw [gate, coeff_map, B0, map_one]

theorem split_gate (m : ℕ) :
    gate m = half m * (F m L * F m K) := by
  have h : gate m = F m K * F m L * F m R * F m K := by
    simp only [gate, B, P, four, F, L, R, series_mul, map_mul]
  rw [h, half, (f_commute m).right_comm, mul_assoc (F m K * F m R)]

theorem half0 (m : ℕ) : coeff 0 (half m) = 1 := by
  rw [half, coeff0, f0, f0, one_mul]

variable {m : ℕ} (X : Endo (m + 2))

theorem intertwine : action X * gate (m + 1) = gate (m + 1) * C (tail (m + 2) X) := by
  have h : constantCoeff B = (↑(1 : Bondˣ) : Bond) := (coeff_zero_eq_constantCoeff_apply B).symm.trans B0
  rw [action, gate, mul_assoc, ← map_mul, invOfUnit_mul B 1 h, map_one, mul_one]

theorem action_zero : coeff 0 (action X) = tail (m + 2) X := by
  have h := congrArg (coeff 0) (intertwine X)
  rwa [coeff0, coeff_mul_C, gate0, mul_one, one_mul] at h

theorem action_short (h : Short X) (n : ℕ) : coeff (n + 1) (action X) = 0 := by
  obtain ⟨T, rfl⟩ := h
  have c : Commute (C (tail (m + 2) (tail (m + 1) T))) (gate (m + 1)) := by
    apply commutes_C.mpr
    intro i
    rw [gate, coeff_map]
    exact (commute_tail _ _).symm
  have e : action (tail (m + 1) T) = C (tail (m + 2) (tail (m + 1) T)) :=
    cancel_normalized (gate0 _) ((intertwine _).trans c.symm.eq)
  rw [e]
  simp

theorem half_intertwine (h : Passive X) :
    action X * half (m + 1) = half (m + 1) * C (tail (m + 2) X) := by
  have c := (f_comm (skipL X)).mul_left (f_comm h)
  have u : coeff 0 (F (m + 1) L * F (m + 1) K) = 1 := by rw [coeff0, f0, f0, mul_one]
  apply cancel_normalized u
  rw [mul_assoc, ← split_gate, intertwine, split_gate, mul_assoc, c.eq, mul_assoc]

theorem expand (j : ℕ) : coeff j (W (m + 1)) =
    ∑ p ∈ Finset.antidiagonal j, coeff p.1 (action (coeff p.2 (W m))) := by
  rw [W, transport, sandwich_coeff]
  simp only [coeff_map, action, gate]

theorem expand_succ (j : ℕ) : coeff (j + 1) (W (m + 1)) =
    tail (m + 2) (coeff (j + 1) (W m)) +
      ∑ p ∈ Finset.antidiagonal j, coeff (p.1 + 1) (action (coeff p.2 (W m))) := by
  rw [expand, Finset.Nat.sum_antidiagonal_succ, action_zero]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
