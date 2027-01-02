module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsEntry
public import Lean4QIntegrability.Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.Telescoping
import Mathlib.Tactic.NormNum

/-!
# Reduction of the open row and exact support on the ring
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open LocalCoordinates (siteBasis siteBasis_unit)
open Subwindow (within)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
  (commute_site_embed)
open Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition
  (translationSum_within_one)
open Chain (translationSum rangeLE)
local notation "sc" => Fin.cons (α := fun _ => Site)

theorem tail_injective (m : ℕ) : Function.Injective (tail m) := by
  intro X Y eq
  ext s t
  have a := congrFun (congrFun eq (sc 0 s)) (sc 0 t)
  simpa only [tail_entry, ↓reduceIte] using a

variable {N : ℕ}

theorem compress (k m : ℕ) (big : k ≤ m) (fit : m + 2 ≤ N) :
    ∃ X : Endo (k + 2), translationSum .periodic fit (PowerSeries.coeff (2 * k) (W m)) =
        translationSum .periodic (by omega : k + 2 ≤ N) X ∧
      ⁅last k, X⁆ = PowerSeries.coeff (2 * k) (marked k) := by
  induction m, big using Nat.le_induction with
  | base => exact ⟨_, rfl, (marked_coeff _ _).symm⟩
  | succ m ge ih =>
    by_cases e : m = k
    · subst m
      obtain ⟨X, q⟩ := (upper k).1 (2 * k) (by omega)
      refine ⟨X, ?_, ?_⟩
      · rw [q]
        exact translationSum_within_one fit X
      · have u := marked_evolves.stable_at (2 * k) (lower k).1
        rw [marked_coeff, q, last_tail] at u
        apply tail_injective (k + 2)
        simpa only [Ring.lie_def, map_sub, map_mul] using u
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨X, t, h⟩ := ih (by omega)
    have u := evolves.stable_at (m := n + 1) (2 * k) (fun i hi => (upper n).1 i (by omega))
    refine ⟨X, ?_, h⟩
    rw [u]
    exact (translationSum_within_one fit _).trans t

theorem shorter {m : ℕ} (X : Endo (m + 2)) (room : 2 * (m + 2) ≤ N)
    (low : translationSum .periodic (by omega : m + 2 ≤ N) X ∈ rangeLE Site .periodic N (m + 1)) :
    test ⁅last m, X⁆ = 0 := by
  have hd : 0 < 3 := by decide
  let i : Fin N := ⟨0, by omega⟩
  have top := (assemble_lower_iff (siteBasis hd) (siteBasis_unit hd) (k := m + 1)
    room (fun _ => X)).mp low i
  have s := Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.split
    (siteBasis_unit hd) (k := m + 1) X top
  obtain ⟨Y, Z, t⟩ : ∃ Y Z : Endo (m + 1), X = tail (m + 1) Y +
      Op.embed (within 0 (by omega : 0 + (m + 1) ≤ m + 2)) Z := ⟨_,_, s⟩
  have off : Commute (last m) (Op.embed (within 0 (by omega : 0 + (m + 1) ≤ m + 2)) Z) := by
    unfold last
    apply commute_site_embed
    intro j eq
    have g := congrArg Fin.val eq
    change 0 + j.val = m + 1 at g
    omega
  have q : ∃ U, last m = tail (m + 1) U := by
    refine ⟨Op.site tag (Fin.last m), ?_⟩
    change Op.site tag _ = Op.embed _ (Op.site _ _)
    rw [Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.embed_site]
    congr 1
    ext
    change m + 1 = 1 + m
    omega
  obtain ⟨U, u⟩ := q
  rw [t, lie_add, off.lie_eq, add_zero, u]
  have a : ⁅tail (m + 1) U, tail (m + 1) Y⁆ = tail (m + 1) ⁅U, Y⁆ := by
    simp only [Ring.lie_def, map_sub, map_mul]
  rw [a, test_tail]

theorem exact_range (k : ℕ) (room : 2 * (k + 2) ≤ N) :
    total B D N (2 * k) ∈ rangeLE Site .periodic N (k + 2) ∧
    total B D N (2 * k) ∉ rangeLE Site .periodic N (k + 1) := by
  have fit : 2 * k + 2 ≤ N := by omega
  obtain ⟨X, t, h⟩ := compress k (2 * k) (by omega) fit
  rw [total, dite_eq_left fit, density, show transport B D = W from rfl, t]
  refine ⟨Chain.translationSum_mem_rangeLE _ le_rfl _, fun low => ?_⟩
  have g := shorter X room low
  rw [h, test_formula] at g
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)) g

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
