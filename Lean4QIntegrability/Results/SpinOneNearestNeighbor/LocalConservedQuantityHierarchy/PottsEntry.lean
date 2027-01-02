module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsStream
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A non-cancelling endpoint coefficient
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

local notation "sc" => Fin.cons (α := fun _ => Site)

def finish : (n : ℕ) → Config (n + 1)
  | 0 => ![2]
  | n + 1 => sc 0 (finish n)

def flat : (n : ℕ) → Config (n + 1)
  | 0 => ![0]
  | n + 1 => sc 0 (flat n)

def test {m : ℕ} (X : Endo (m + 2)) := X (sc 1 (finish m)) (sc 0 (flat m))

theorem test_add {m : ℕ} (X Y : Endo (m + 2)) : test (X + Y) = test X + test Y := rfl

theorem test_tail {m : ℕ} (X : Endo (m + 1)) : test (tail (m + 1) X) = 0 := by
  rw [test, tail_entry]
  simp

theorem joined_rev {m : ℕ} (A : Bond) (C : Endo (m + 1)) (a b t : Site)
    (s : Config m) (u : Config (m + 1)) :
    (tail (m + 1) C * front m A) (sc t u) (sc a (sc b s)) =
      ∑ c : Site, C u (sc c s) * A ![t, c] ![a, b] := by
  rw [Matrix.mul_apply, sum_cons]
  simp only [sum_cons (m := m), front_entry, tail_entry, ite_mul, mul_ite, zero_mul, mul_zero]
  simp [Finset.sum_ite_irrel]

theorem first_diagonal (m : ℕ) :
    front m L = Matrix.diagonal (fun s : Config (m + 2) => (![0, 3, 0] (s 0) : ℂ)) := by
  rw [first_L]
  ext s t
  rw [Op.site, Op.tensor_apply]
  by_cases e : s = t
  · subst t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 0), Function.update_self,
      Matrix.diagonal_apply_eq]
    have u : ∀ i ∈ Finset.univ.erase (0 : Fin (m + 2)),
        Function.update (fun _ => (1 : TL.Local)) 0 V i (s i) (s i) = 1 := by
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Matrix.one_apply_eq]
    rw [Finset.prod_eq_one u, mul_one, V, Clock.field, Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ e]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp e
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  by_cases z : j = 0
  · subst j; rw [Function.update_self, V, Clock.field, Matrix.diagonal_apply_ne _ hj]
  · rw [Function.update_of_ne z, Matrix.one_apply_ne hj]

theorem field_entry {m : ℕ} (X : Endo (m + 2)) (i j : Site) (s t : Config (m + 1)) :
    ⁅front m L, X⁆ (sc i s) (sc j t) =
      ((![0, 3, 0] i : ℂ) - ![0, 3, 0] j) * X (sc i s) (sc j t) := by
  rw [Ring.lie_def, first_diagonal, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Fin.cons_zero]
  ring

theorem advance {m : ℕ} (X : Endo (m + 2)) :
    test ⁅front (m + 1) K, tail (m + 2) ⁅front m L, X⁆⁆ = 3 * test X := by
  rw [test, finish, flat, Ring.lie_def, Matrix.sub_apply, joined, joined_rev]
  simp only [Fin.sum_univ_three, field_entry]
  norm_num [K, Clock.interaction, Clock.cycle, Clock.act, Clock.up, Clock.down, test]

theorem step_test (m : ℕ) :
    test (coeff (2 * (m + 1)) (marked (m + 1))) = 3 * test (coeff (2 * m) (marked m)) := by
  obtain ⟨h, g⟩ := lower m
  obtain ⟨T, t⟩ := second_active (g (2 * m) (by omega))
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, marked_evolves.second (2 * m) h,
    action_first_tail (g _ le_rfl), t, test_add, test_add, test_add,
    test_tail, test_tail, test_tail, zero_add, zero_add, add_zero, advance]

theorem test_formula (m : ℕ) : test (coeff (2 * m) (marked m)) = 2 * 3 ^ m := by
  induction m with
  | zero =>
    rw [marked_coeff, Nat.mul_zero, W0, pow_zero, mul_one]
    exact marked_initial
  | succ m ih =>
    rw [step_test, ih, pow_succ]
    ring

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
