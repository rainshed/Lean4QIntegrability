module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperRows
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperEntry
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# The exact leading coefficient of the superintegrable charges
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

open Chain (rangeLE_mono)

variable {N : ℕ}

theorem top_comm (n : ℕ) (fit : n + 3 ≤ N) :
    delta (total (by omega : 2 ≤ N) g) (total (by omega : n + 2 ≤ N) (word n)) -
      (4 : ℂ) • total fit (word (n + 1)) ∈ small N (n + 2) := by
  let X := total (by omega : n + 2 ≤ N) (internalBracket g (word n))
  have h : X ∈ small N (n + 2) := Chain.translationSum_mem_rangeLE _ le_rfl _
  rw [delta, comm_total (m := n + 1) fit, growth, plus_total]
  convert Submodule.add_mem _ h h using 1
  unfold X
  module

variable (room : 4 ≤ N)
include room

local notation "A₀" => A (by omega : 2 ≤ N)
local notation "B₀" => B (by omega : 2 ≤ N)
local notation "G₀" => ⁅B₀, A₀⁆

theorem leading (n : ℕ) (fit : n + 2 ≤ N) :
    row A₀ B₀ (n + 1) - (4 : ℂ) ^ n • total fit (word n) ∈ small N (n + 1) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul, word]
    change B₀ - B₀ ∈ _
    rw [sub_self]
    exact Submodule.zero_mem _
  | succ n ih =>
    have low := raise_range room (ih (by omega))
    have low' : row A₀ B₀ n ∈ small N (n + 2) := rangeLE_mono (by omega) (small_up room n)
    have top := Submodule.smul_mem (small N (n + 2)) ((4 : ℂ) ^ n) (top_comm n fit)
    rw [← density (by omega : 3 ≤ N)] at top
    rw [rising room, pow_succ]
    convert Submodule.add_mem _ (Submodule.add_mem _ low top) low' using 1
    simp only [delta, lie_sub, lie_smul]
    module

theorem near (l : ℂ) (n : ℕ) (pos : 1 ≤ n) (fit : n + 2 ≤ N) :
    integral A₀ B₀ l n - (l * 4 ^ n) • total fit (word n) ∈ small N (n + 1) := by
  have u := Submodule.add_mem _ (drop_ends room l n pos)
    (Submodule.smul_mem _ l (leading room n fit))
  rwa [smul_sub, smul_smul, sub_add_sub_cancel] at u

theorem precise (l : ℂ) (nz : l ≠ 0) (n : ℕ) (pos : 1 ≤ n) (fit : 2 * (n + 2) ≤ N) :
    integral A₀ B₀ l n ∈ small N (n + 2) ∧ integral A₀ B₀ l n ∉ small N (n + 1) := by
  have low := near room l n pos (by omega : n + 2 ≤ N)
  have hi : total (by omega : n + 2 ≤ N) (word n) ∈ small N (n + 2) :=
    Chain.translationSum_mem_rangeLE _ le_rfl _
  have scale : l * 4 ^ n ≠ 0 := mul_ne_zero nz (pow_ne_zero _ (by norm_num))
  constructor
  · have a := Submodule.add_mem _ (rangeLE_mono (by omega) low)
      (Submodule.smul_mem _ (l * 4 ^ n) hi)
    rwa [sub_add_cancel] at a
  · intro q
    have u := Submodule.sub_mem _ q low
    rw [sub_sub_cancel] at u
    have v := Submodule.smul_mem _ (l * 4 ^ n)⁻¹ u
    rw [inv_smul_smul₀ scale] at v
    exact length n fit v

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
