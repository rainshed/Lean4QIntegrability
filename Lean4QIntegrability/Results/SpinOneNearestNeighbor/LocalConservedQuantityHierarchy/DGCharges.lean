module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.DGGap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# A commuting pencil attached to a Dolan–Grady pair
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager

noncomputable section

variable {M : Type} [LieRing M]

theorem same_gap {A : ℤ → M} (all : ∀ d : ℕ, Constant A d)
    {i j u v : ℤ} (e : i - j = u - v) : ⁅A i, A j⁆ = ⁅A u, A v⁆ := by
  by_cases h : 0 ≤ i - j
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
    rw [show i = j + n by omega, show u = v + n by omega, all n, all n]
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - i by omega)
  rw [neg_comm (A j), neg_comm (A v) (A u), show j = i + n by omega, show v = u + n by omega,
    all n, all n]

def pair (A : ℤ → M) (i : ℤ) (k : ℕ) := A (i + k) + A (i - k)

theorem pair_swap {A : ℤ → M} (all : ∀ d : ℕ, Constant A d) (i j : ℤ) (k m : ℕ) :
    ⁅pair A i k, pair A j m⁆ = ⁅pair A i m, pair A j k⁆ := by
  simp only [pair, add_lie, lie_add]
  rw [same_gap all (i := i + k) (j := j + m) (u := i - m) (v := j - k) (by omega),
    same_gap all (i := i + k) (j := j - m) (u := i + m) (v := j - k) (by omega),
    same_gap all (i := i - k) (j := j + m) (u := i - m) (v := j + k) (by omega),
    same_gap all (i := i - k) (j := j - m) (u := i + m) (v := j + k) (by omega)]
  abel

variable [LieAlgebra ℂ M] {x y : M} (a : Cubic x y) (b : Cubic y x)

def integral (x y : M) (l : ℂ) (k : ℕ) :=
  pair (line x y) 0 k + l • pair (line x y) 1 k

theorem integral_zero (x y : M) (l : ℂ) : integral x y l 0 = (2 : ℂ) • (x + l • y) := by
  have e : line x y 0 = x := rfl
  have f : line x y 1 = y := rfl
  simp only [integral, pair, Nat.cast_zero, add_zero, sub_zero, e, f, smul_add, two_smul]

include a b

theorem gaps (n : ℕ) : Constant (line x y) n ∧ Acts (line x y) n := by
  apply onsager
  · intro i
    rw [Nat.cast_one, adjacent a b]
    rfl
  intro i
  rw [Nat.cast_one]
  exact recur a b i

theorem joint (l : ℂ) (k m : ℕ) :
    ⁅integral x y l k, integral x y l m⁆ = 0 := by
  have h (i j : ℤ) := pair_swap (fun n => (gaps a b n).1) i j k m
  have diag (i : ℤ) : ⁅pair (line x y) i k, pair (line x y) i m⁆ = 0 := by
    have r := h i i
    rw [neg_comm (pair (line x y) i k) (pair (line x y) i m)] at r
    linear_combination (norm := module) (1 / 2 : ℂ) • r
  simp only [integral, add_lie, lie_add, smul_lie, lie_smul, diag, smul_zero, zero_add, add_zero]
  rw [h 0 1, neg_comm (pair (line x y) 1 k), smul_neg, add_neg_cancel]

theorem conserved (l : ℂ) (k : ℕ) :
    ⁅x + l • y, integral x y l k⁆ = 0 := by
  have t := joint a b l 0 k
  rw [integral_zero, smul_lie] at t
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
