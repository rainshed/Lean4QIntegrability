module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperField
import Mathlib.Tactic.FinCases

/-!
# Reduction of three commutators to the centered three-site window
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

open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site commute_site_embed)

def Insulated (X : TL.Triple) :=
  Commute (front 2 K) (tail 3 X) ∧ Commute (init 3 X) (back 2 K)

theorem Insulated.bracket {X Y : TL.Triple} (a : Insulated X) (b : Insulated Y) :
    Insulated ⁅X, Y⁆ := by
  unfold Insulated
  rw [Ring.lie_def, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]
  exact ⟨(a.1.mul_right b.1).sub_right (b.1.mul_right a.1),
    (a.2.mul_left b.2).sub_left (b.2.mul_left a.2)⟩

theorem inside_block : Insulated block := by
  unfold Insulated
  rw [block, ← front_left, ← back_right, map_add, map_add, front_push, back_push]
  exact ⟨(left_adj 1).add_right (off _ _ 0), (off _ _ 0).add_left (right_adj 1)⟩

theorem inside_weight : Insulated (middle weight) := by
  unfold Insulated
  rw [mid_left, ← front_left, front_push]
  have a : Commute (front 2 K) (tail 3 (front 1 (V 1))) := by
    rw [on_next 0]
    exact Train.commute_tail _ _
  refine ⟨a, ?_⟩
  change Commute (Op.embed (within 0 _) (Op.site field 1)) (Op.embed (within 2 _) K)
  rw [embed_site]
  exact commute_site_embed _ _ _ (by decide)

theorem internal (X : TL.Triple) : internalBracket K X = ⁅block, X⁆ := by
  rw [internalBracket, Fin.sum_univ_two, block, add_lie]
  change ⁅front 1 K, X⁆ + ⁅back 1 K, X⁆ = _
  rw [front_left, back_right]

variable {N : ℕ} (room : 4 ≤ N)

include room

theorem interaction_global {X : TL.Triple} (h : Insulated X) :
    ⁅B (by omega : 2 ≤ N), total (by omega : 3 ≤ N) X⁆ =
      total (by omega : 3 ≤ N) ⁅block, X⁆ := by
  have l : growLeft K X = 0 := h.1.lie_eq
  have r : growRight K X = 0 := h.2.lie_eq
  rw [B, comm_total (m := 2) room, l, r, sub_zero, zero_total, zero_add, internal]

theorem dg_second : Cubic (B (by omega : 2 ≤ N)) (A (by omega : 2 ≤ N)) := by
  have a : A (by omega : 2 ≤ N) = total (by omega : 3 ≤ N) (middle weight) := by
    rw [mid_left, overlap, shift_right]
  have c := inside_block.bracket inside_weight
  rw [Cubic, a, interaction_global room inside_weight, interaction_global room c,
    interaction_global room (inside_block.bracket c),
    show ⁅block, ⁅block, ⁅block, middle weight⁆⁆⁆ = _ from interaction_cubic]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
