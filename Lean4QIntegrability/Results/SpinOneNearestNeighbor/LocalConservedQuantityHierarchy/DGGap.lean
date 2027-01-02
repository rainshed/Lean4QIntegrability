module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.DGRow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# The Onsager relations from the reflection recurrence

For a fixed gap d write C(s) for the bracket at gap d+1. Its first
difference is independent of s by the recurrence. Applying the Jacobi
identity in the other order identifies its difference over d steps
with the negative of a single step. Characteristic zero kills the step.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager

noncomputable section

variable {M : Type} [LieRing M]

theorem derivation (g x y : M) :
    delta g ⁅x, y⁆ = ⁅delta g x, y⁆ + ⁅x, delta g y⁆ := by
  simp only [delta, leibniz_lie g x, add_lie, lie_add]
  abel

theorem bracket_derivation (x y z : M) :
    delta ⁅x, y⁆ z = delta ⁅x, z⁆ y + delta ⁅z, y⁆ x := by
  have e : ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅⁅z, y⁆, x⁆ := by
    rw [neg_comm z, leibniz_lie, neg_comm x z, neg_lie, neg_comm ⁅z, y⁆ x]
    abel
  simp only [delta, e]
  abel

def Constant (A : ℤ → M) (d : ℕ) : Prop :=
  ∀ i : ℤ, ⁅A (i + d), A i⁆ = ⁅A d, A 0⁆

def Acts (A : ℤ → M) (d : ℕ) : Prop :=
  ∀ i : ℤ, delta ⁅A d, A 0⁆ (A i) = A (i + d) - A (i - d)

def atGap (A : ℤ → M) (d : ℕ) (i : ℤ) := ⁅A (i + d), A i⁆

variable {A : ℤ → M} {d : ℕ}

theorem first_diff (p : Constant A d) (q : Constant A (d + 1)) (shift : Acts A 1)
    (i : ℤ) : atGap A (d + 2) i - atGap A (d + 2) (i - 1) =
      delta ⁅A 1, A 0⁆ ⁅A (d + 1 : ℕ), A 0⁆ := by
  have r (j : ℤ) : delta ⁅A 1, A 0⁆ (A j) = A (j + 1) - A (j - 1) := by simpa using shift j
  rw [← q i, derivation, r, r, sub_lie, lie_sub]
  unfold atGap
  rw [show i + ↑(d + 1 : ℕ) + 1 = i + ↑(d + 2 : ℕ) by omega,
    show i + ↑(d + 1 : ℕ) - 1 = i + d by omega, p i,
    show i - 1 + ↑(d + 2 : ℕ) = i + ↑(d + 1 : ℕ) by omega]
  have e : ⁅A (i + ↑(d + 1 : ℕ)), A (i + 1)⁆ = ⁅A d, A 0⁆ := by
    rw [show i + ↑(d + 1 : ℕ) = i + 1 + d by omega, p]
  rw [e]
  abel

theorem long_diff (p : Constant A d) (q : Acts A (d + 1)) :
    atGap A (d + 2) 0 - atGap A (d + 2) (-↑(d + 1 : ℕ)) =
      -delta ⁅A 1, A 0⁆ ⁅A (d + 1 : ℕ), A 0⁆ := by
  have skew (x y : M) : -delta x y = delta y x := by
    rw [delta, delta, neg_add, lie_skew]
  rw [skew, derivation, q, q, sub_lie, lie_sub]
  have r : ⁅A (1 - ↑(d + 1 : ℕ)), A 0⁆ = -⁅A d, A 0⁆ := by
    rw [neg_comm, ← p (1 - ↑(d + 1 : ℕ))]
    have u : 1 - ↑(d + 1 : ℕ) + (d : ℤ) = 0 := by omega
    rw [u]
  have t : ⁅A 1, A (0 + ↑(d + 1 : ℕ))⁆ = -⁅A d, A 0⁆ := by
    rw [neg_comm, show (0 : ℤ) + ↑(d + 1 : ℕ) = 1 + d by omega, p]
  rw [r, t]
  unfold atGap
  rw [show (0 : ℤ) + ↑(d + 2 : ℕ) = 1 + ↑(d + 1 : ℕ) by omega,
    show -(↑(d + 1 : ℕ) : ℤ) + ↑(d + 2 : ℕ) = 1 by omega, zero_sub]
  abel

theorem iterate_diff {f : ℤ → M} {J : M} (e : ∀ i, f i - f (i - 1) = J)
    (n : ℕ) (i : ℤ) : f i - f (i - n) = n • J := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show i - ↑(n + 1 : ℕ) = i - ↑n - 1 by omega, succ_nsmul, ← ih, ← e (i - ↑n)]
    abel

theorem longer_action (s : Constant A (d + 1)) (p : Constant A d)
    (q : Acts A d) (r : Acts A 1) (one : Constant A 1) : Acts A (d + 1) := by
  intro m
  have t : ⁅A (m + d), A (m - 1)⁆ = ⁅A (d + 1 : ℕ), A 0⁆ := by
    rw [← s (m - 1), show m - 1 + ↑(d + 1 : ℕ) = m + d by omega]
  have u : ⁅A m, A (m - 1)⁆ = ⁅A 1, A 0⁆ := by
    simpa using one (m - 1)
  rw [← t, bracket_derivation, p, u, q]
  have e : delta ⁅A 1, A 0⁆ (A (m + d)) = A (m + d + 1) - A (m + d - 1) := by simpa using r (m + d)
  rw [e, show m + d - 1 = m - 1 + d by omega, show m + d + 1 = m + ↑(d + 1 : ℕ) by omega,
    show m - 1 - ↑d = m - ↑(d + 1 : ℕ) by omega]
  abel

theorem zero_diff {f : ℤ → M} (h : ∀ i, f i - f (i - 1) = 0) (i : ℤ) :
    f i = f 0 := by
  by_cases hi : 0 ≤ i
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have t := iterate_diff h j (↑j)
    simpa [sub_eq_zero] using t
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -i by omega)
    have t := iterate_diff h j 0
    rw [show (0 : ℤ) - j = i by omega, smul_zero, sub_eq_zero] at t
    exact t.symm

variable [LieAlgebra ℂ M]

theorem longer (p : Constant A d) (q : Constant A (d + 1))
    (r : Acts A (d + 1)) (shift : Acts A 1) : Constant A (d + 2) := by
  let J := delta ⁅A 1, A 0⁆ ⁅A (d + 1 : ℕ), A 0⁆
  have e := first_diff p q shift
  have a : (d + 1) • J = -J := by
    have h := iterate_diff e (d + 1) 0
    rw [zero_sub, long_diff p r] at h
    exact h.symm
  have z : J = 0 := by
    have u : ((↑(d + 2 : ℕ) : ℂ)) • J = 0 := by
      rw [Nat.cast_smul_eq_nsmul, succ_nsmul, a, neg_add_cancel]
    exact (smul_eq_zero.mp u).resolve_left (by norm_cast)
  intro i
  have s := zero_diff (f := atGap A (d + 2)) (fun m => (e m).trans z) i
  simpa only [atGap, zero_add] using s

theorem onsager (one : Constant A 1) (shift : Acts A 1) (n : ℕ) :
    Constant A n ∧ Acts A n := by
  have pair (d : ℕ) : Constant A d ∧ Constant A (d + 1) ∧ Acts A (d + 1) := by
    induction d with
    | zero =>
      refine ⟨?_, one, shift⟩
      intro i
      simp
    | succ d ih =>
      obtain ⟨p, q, r⟩ := ih
      have s := longer p q r shift
      exact ⟨q, s, longer_action s q r shift one⟩
  cases n with
  | zero =>
    refine ⟨(pair 0).1, ?_⟩
    intro i
    simp [delta]
  | succ n => exact (pair n).2

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
