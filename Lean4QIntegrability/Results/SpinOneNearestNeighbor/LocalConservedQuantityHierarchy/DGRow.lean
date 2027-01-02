module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.DGReflect
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# A doubly infinite sequence of reflections
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager

noncomputable section

variable {M : Type} [LieRing M] [LieAlgebra ℂ M]

def row (x y : M) : ℕ → M
  | 0 => x
  | 1 => y
  | n + 2 => reflect (row x y (n + 1)) (row x y n)

def line (x y : M) : ℤ → M
  | .ofNat i => row x y i
  | .negSucc i => row y x (i + 2)

omit [LieAlgebra ℂ M] in
theorem pos (x y : M) (n : ℕ) : line x y n = row x y n := rfl

omit [LieAlgebra ℂ M] in
theorem neg (x y : M) (n : ℕ) : line x y (1 - (n : ℤ)) = row y x n := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · rw [show 1 - ((n + 2 : ℕ) : ℤ) = Int.negSucc n by omega]
    rfl

def delta (g t : M) := ⁅g, t⁆ + ⁅g, t⁆

theorem delta_scale (g t : M) : delta g t = (2 : ℂ) • ⁅g, t⁆ := (two_smul _ _).symm

omit [LieAlgebra ℂ M] in
theorem delta_neg (g t : M) : delta (-g) t = -delta g t := by
  rw [delta, delta, neg_lie, neg_add]

variable {x y : M} (a : Cubic x y) (b : Cubic y x)

include a b

theorem neighbor (n : ℕ) :
    Cubic (row x y n) (row x y (n + 1)) ∧ Cubic (row x y (n + 1)) (row x y n) ∧
    ⁅row x y (n + 1), row x y n⁆ = ⁅y, x⁆ := by
  induction n with
  | zero => exact ⟨a, b, rfl⟩
  | succ n ih =>
    rw [row]
    exact ⟨same_side ih.2.1, other_side ih.2.1 ih.1, (flip_comm ih.2.1).trans ih.2.2⟩

theorem row_diff (n : ℕ) :
    delta ⁅y, x⁆ (row x y (n + 1)) = row x y (n + 2) - row x y n := by
  rw [← (neighbor a b n).2.2, row, reflect, delta, neg_comm (row x y (n + 1))]
  abel

theorem adjacent (i : ℤ) : ⁅line x y (i + 1), line x y i⁆ = ⁅y, x⁆ := by
  by_cases h : 0 ≤ i
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact (neighbor a b n).2.2
  · obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    rw [show i + 1 = 1 - (n : ℤ) by omega, show i = 1 - ((n + 1 : ℕ) : ℤ) by omega, neg, neg]
    rw [neg_comm, (neighbor b a n).2.2, lie_skew]

theorem recur (i : ℤ) :
    delta ⁅y, x⁆ (line x y i) = line x y (i + 1) - line x y (i - 1) := by
  by_cases h : 0 < i
  · obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 by omega)
    rw [show i + 1 = ((n + 2 : ℕ) : ℤ) by omega, e, show i = ((n + 1 : ℕ) : ℤ) by omega]
    exact row_diff a b n
  · obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    rw [show i + 1 = 1 - (n : ℤ) by omega, show i - 1 = 1 - ((n + 2 : ℕ) : ℤ) by omega,
      show i = 1 - ((n + 1 : ℕ) : ℤ) by omega, neg, neg, neg, neg_comm, delta_neg,
      row_diff b a n, neg_sub]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
