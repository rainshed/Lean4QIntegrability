module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperBoundary
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.DGCharges
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Range estimates for the two halves of the reflection sequence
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

open Chain (rangeLE rangeLE_mono)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site site_mem_rangeLE_one)

variable {N : ℕ}
abbrev small (N k : ℕ) := rangeLE Site .periodic N k

theorem field_small (sz : 2 ≤ N) : A sz ∈ small N 1 := by
  change (∑ i : Fin N, Op.embed (Chain.shift i sz) (Op.site field 0)) ∈ _
  apply Submodule.sum_mem
  intro i _
  rw [embed_site]
  exact site_mem_rangeLE_one _ _ _

theorem bond_small (sz : 2 ≤ N) : B sz ∈ small N 2 :=
  Chain.translationSum_mem_rangeLE sz le_rfl _

variable (room : 4 ≤ N)
include room

local notation "A₀" => A (by omega : 2 ≤ N)
local notation "B₀" => B (by omega : 2 ≤ N)
local notation "G₀" => ⁅B₀, A₀⁆

theorem raise_range {X : Endo N} {k : ℕ} (low : X ∈ small N k) :
    delta G₀ X ∈ small N (k + 1) := by
  rw [delta, density (by omega : 3 ≤ N)]
  have a := bond_sum_lie_mem (by omega : 2 ≤ N) g low
  exact Submodule.add_mem _ a a

theorem rising (n : ℕ) : row A₀ B₀ (n + 2) =
    delta G₀ (row A₀ B₀ (n + 1)) + row A₀ B₀ n :=
  (eq_sub_iff_add_eq.mp (row_diff (dg_first (by omega : 3 ≤ N)) (dg_second room) n)).symm

theorem falling (n : ℕ) : row B₀ A₀ (n + 2) =
    -delta G₀ (row B₀ A₀ (n + 1)) + row B₀ A₀ n := by
  have e := row_diff (dg_second room) (dg_first (by omega : 3 ≤ N)) n
  rw [neg_comm B₀ A₀, delta_neg] at e
  exact (eq_sub_iff_add_eq.mp e).symm

theorem small_up (n : ℕ) : row A₀ B₀ n ∈ small N (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => exact field_small _
  | one => exact bond_small _
  | more n a b =>
    rw [rising room]
    exact Submodule.add_mem _ (raise_range room b) (rangeLE_mono (by omega) a)

theorem small_down (n : ℕ) : row B₀ A₀ (n + 1) ∈ small N (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => exact field_small _
  | one =>
    rw [falling room 0]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (raise_range room (field_small _))) (bond_small _)
  | more n a b =>
    rw [falling room (n + 1)]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (raise_range room b)) (rangeLE_mono (by omega) a)

theorem drop_ends (l : ℂ) (k : ℕ) (positive : 1 ≤ k) :
    integral A₀ B₀ l k - l • row A₀ B₀ (k + 1) ∈ small N (k + 1) := by
  have r : line A₀ B₀ (1 + (k : ℤ)) = row A₀ B₀ (k + 1) := by
    rw [show (1 : ℤ) + k = ↑(k + 1 : ℕ) by omega]; rfl
  have s : line A₀ B₀ (0 - (k : ℤ)) = row B₀ A₀ (k + 1) := by
    rw [show (0 : ℤ) - k = 1 - ↑(k + 1 : ℕ) by omega, neg]
  have low : row B₀ A₀ k ∈ small N (k + 1) := by
    cases k with
    | zero => omega
    | succ n => exact rangeLE_mono (by omega) (small_down room n)
  rw [integral, pair, pair, zero_add, pos, s, r, neg, smul_add,
    add_comm (l • row A₀ B₀ (k + 1)), ← add_assoc, add_sub_cancel_right]
  exact Submodule.add_mem _ (Submodule.add_mem _ (small_up room k) (small_down room k))
    (Submodule.smul_mem _ _ low)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
