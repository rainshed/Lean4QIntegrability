module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsGate
import Mathlib.Tactic.FinCases

/-!
# Overlapping bonds and the first site of a transported insertion
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
  (embed_site commute_site_embed)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Subwindow (within)

abbrev L : Bond := Op.site V 0
abbrev R : Bond := Op.site V 1

def Passive {m : ℕ} (X : Endo (m + 2)) : Prop :=
  Commute (front (m + 1) K) (tail (m + 2) X)

def Short {m : ℕ} (X : Endo (m + 2)) : Prop :=
  ∃ T, X = tail (m + 1) T

theorem Short.passive {m : ℕ} {X : Endo (m + 2)} (h : Short X) : Passive X := by
  obtain ⟨Y, rfl⟩ := h
  exact commute_tail _ _

theorem passive_add {m : ℕ} {X Y : Endo (m + 2)} (x : Passive X) (y : Passive Y) :
    Passive (X + Y) := by
  unfold Passive
  rw [map_add]
  exact Commute.add_right x y

theorem passive_tail {m : ℕ} (X : Endo (m + 1)) : Passive (tail (m + 1) X) :=
  commute_tail _ _

theorem short_add {m : ℕ} {X Y : Endo (m + 2)} (x : Short X) (y : Short Y) :
    Short (X + Y) := by
  obtain ⟨U, rfl⟩ := x
  obtain ⟨V, rfl⟩ := y
  exact ⟨U + V, (map_add _ _ _).symm⟩

theorem glued {A B : Bond} (c : Commute (leftBond A) (rightBond B)) (m : ℕ) :
    Commute (front (m + 1) A) (tail (m + 2) (front m B)) := by
  let e := within 0 (by omega : 0 + 3 ≤ m + 3)
  have g := c.map (emb e)
  have left (X : Bond) : emb e (leftBond X) = front (m + 1) X := by
    change Op.embed e (Op.embed _ X) = Op.embed _ X
    rw [Op.embed_embed]
    congr 1
    ext i
    fin_cases i <;> rfl
  have right (X : Bond) : emb e (rightBond X) = tail (m + 2) (front m X) := by
    change Op.embed e (Op.embed _ X) = Op.embed _ (Op.embed _ X)
    rw [Op.embed_embed, Op.embed_embed]
    congr 1
    ext i
    fin_cases i <;> rfl
  rwa [left, right] at g

theorem frontK (m : ℕ) : Passive (front m K) :=
  glued (Clock.commute 1 1 1 1 1 1) m

theorem skipL {m : ℕ} (X : Endo (m + 1)) :
    Commute (front m L) (tail (m + 1) X) := by
  change Commute (Op.embed (within 0 _) (Op.site V 0)) (Op.embed (within 1 _) X)
  rw [embed_site]
  apply commute_site_embed
  intro j eq
  have h := congrArg Fin.val eq
  change 1 + j.val = 0 at h
  omega

theorem right_tail (m : ℕ) : front (m + 1) R = tail (m + 2) (front m L) := by
  change Op.embed (within 0 _) (Op.site V 1) =
    Op.embed (within 1 _) (Op.embed (within 0 _) (Op.site V 0))
  rw [embed_site, embed_site, embed_site]
  rfl

theorem first_L (m : ℕ) : front m L = Op.site V 0 := by
  change Op.embed (within 0 _) (Op.site V 0) = _
  rw [embed_site]
  rfl

theorem front_zero (A : Bond) : front 0 A = A := by
  have r : (within 0 (by decide : 0 + 2 ≤ 2)) = Function.Embedding.refl _ := by
    ext i; fin_cases i <;> rfl
  change Op.embed (within 0 _) A = _
  rw [r]
  ext s t
  rw [Op.embed_apply, ite_eq_left]
  · rfl
  · exact fun i hi => (hi i rfl).elim

theorem frontR (m : ℕ) : Passive (front m R) := by
  cases m with
  | zero =>
    rw [front_zero]
    change Commute (front 1 K) (tail 2 (Op.site V 1))
    change Commute (Op.embed (within 0 _) K) (Op.embed (within 1 _) (Op.site V 1))
    rw [embed_site]
    exact (commute_site_embed _ _ _ (by decide)).symm
  | succ m =>
    rw [right_tail]
    exact passive_tail _

theorem front_centered (X : Bond) (m : ℕ) :
    front m (centered X 3) = front m X + (-(3 / 2 : ℂ)) • (1 : Endo (m + 2)) := by
  change Op.embed _ (X + _) = Op.embed _ X + _
  rw [Op.embed_add, Op.embed_smul, Op.embed_one]

theorem centered_comm {X : Bond} {m : ℕ} {T : Endo (m + 2)}
    (h : Commute (front m X) T) : Commute (front m (centered X 3)) T := by
  rw [front_centered]
  exact h.add_left ((Commute.one_left _).smul_left _)

theorem centered_pass {X : Bond} {m : ℕ} (h : Passive (front m X)) :
    Passive (front m (centered X 3)) := by
  rw [front_centered]
  apply passive_add h
  change Commute _ (Op.embed _ _)
  rw [Op.embed_smul, Op.embed_one]
  exact (Commute.one_right _).smul_right _

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
