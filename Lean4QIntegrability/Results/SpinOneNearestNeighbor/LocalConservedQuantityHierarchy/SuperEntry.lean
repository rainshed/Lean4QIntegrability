module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperWord
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A matrix entry spanning the two marked endpoints
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Clock (up down cycle act)
open Train (front_entry tail_entry joined)
open Train (sum_cons)
open Chain (rangeLE)
open LocalCoordinates (siteBasis siteBasis_unit)

local notation "sc" => Fin.cons (α := fun _ => Site)

theorem joined_rev {m : ℕ} (A : Bond) (C : Endo (m + 1)) (a b t : Site)
    (s : Config m) (u : Config (m + 1)) :
    (tail (m + 1) C * front m A) (sc t u) (sc a (sc b s)) =
      ∑ c : Site, C u (sc c s) * A ![t, c] ![a, b] := by
  rw [Matrix.mul_apply, sum_cons]
  simp only [sum_cons (m := m), front_entry, tail_entry, ite_mul, mul_ite, zero_mul, mul_zero]
  simp [Finset.sum_ite_irrel]

def endAt (x : Site) : (n : ℕ) → Config (n + 1)
  | 0 => ![x]
  | n + 1 => sc 1 (endAt x n)

theorem last_entry (x : Site) (n : ℕ) : endAt x n (Fin.last n) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [endAt, show Fin.last (n + 1) = (Fin.last n).succ by rfl, Fin.cons_succ]; exact ih

theorem diagonal (m : ℕ) :
    front m (V 0) = Matrix.diagonal (fun s : Config (m + 2) => weight (s 0)) := by
  rw [on_left]
  ext s t
  rw [Op.site, Op.tensor_apply]
  by_cases e : s = t
  · subst t
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ 0), Function.update_self,
      Matrix.diagonal_apply_eq]
    have u : ∀ i ∈ Finset.univ.erase (0 : Fin (m + 2)),
        Function.update (fun _ => (1 : TL.Local)) 0 field i (s i) (s i) = 1 := by
      intro i hi
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Matrix.one_apply_eq]
    rw [Finset.prod_eq_one u, mul_one, field, Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ e]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp e
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  by_cases z : j = 0
  · subst j; rw [Function.update_self, field, Matrix.diagonal_apply_ne _ hj]
  · rw [Function.update_of_ne z, Matrix.one_apply_ne hj]

theorem diagonal_entry {m : ℕ} (X : Endo (m + 2)) (i j : Site) (s t : Config (m + 1)) :
    ⁅front m (V 0), X⁆ (sc i s) (sc j t) =
      (weight i - weight j) * X (sc i s) (sc j t) := by
  rw [Ring.lie_def, diagonal, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Fin.cons_zero]
  ring

theorem entry (n : ℕ) (a : Site) :
    word n (sc (up a) (endAt 0 n)) (sc a (endAt 1 n)) = b ^ (n + 1) := by
  induction n generalizing a with
  | zero =>
    rw [word, endAt, endAt]
    fin_cases a <;> norm_num [K, cycle, act, up, down, Fin.cons]
  | succ n ih =>
    have x := ih 1
    have y := ih 0
    rw [show up 0 = 1 from rfl] at y
    rw [show up 1 = 2 from rfl] at x
    rw [extend_left, endAt, endAt, Ring.lie_def, Matrix.sub_apply, joined, joined_rev]
    simp only [Fin.sum_univ_three, diagonal_entry]
    fin_cases a <;> norm_num [K, cycle, act, up, down, weight, x, y] <;> ring

theorem length (m : ℕ) {N : ℕ} (room : 2 * (m + 2) ≤ N) :
    Chain.translationSum .periodic (by omega : m + 2 ≤ N) (word m) ∉
      rangeLE Site .periodic N (m + 1) := by
  intro low
  have hd : 0 < 3 := by decide
  let i : Fin N := ⟨0, by omega⟩
  have top := (assemble_lower_iff (siteBasis hd) (siteBasis_unit hd) (k := m + 1)
    room (fun _ => word m)).mp low i
  have s := Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.split
    (siteBasis_unit hd) (k := m + 1) (word m) top
  obtain ⟨Y, Z, t⟩ : ∃ Y Z : Endo (m + 1), word m = tail (m + 1) Y +
      Op.embed (within 0 (by omega : 0 + (m + 1) ≤ m + 2)) Z := ⟨_,_, s⟩
  have r := entry m 1
  rw [t, Matrix.add_apply, tail_entry, Op.embed_apply] at r
  have o (j : Fin (m + 1)) : within 0 (by omega : 0 + (m + 1) ≤ m + 2) j ≠ Fin.last (m + 1) := by
    intro g
    have z := congrArg Fin.val g
    change 0 + j.val = m + 1 at z
    omega
  rw [ite_eq_right (show up 1 ≠ 1 by decide), ite_eq_right] at r
  · rw [zero_add] at r
    exact pow_ne_zero (m + 1) bn r.symm
  · intro q
    have z := q (Fin.last (m + 1)) o
    rw [show Fin.last (m + 1) = (Fin.last m).succ by rfl, Fin.cons_succ, Fin.cons_succ,
      last_entry, last_entry] at z
    exact zero_ne_one z

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
