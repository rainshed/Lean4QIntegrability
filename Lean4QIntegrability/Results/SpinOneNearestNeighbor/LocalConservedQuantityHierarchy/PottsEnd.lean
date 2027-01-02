module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsStart
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsSpatial
import Mathlib.Tactic.NormNum

/-!
# Right endpoint test and its initial conditions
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

def tag : TL.Local := Matrix.diagonal ![0, 0, 1]
def last (m : ℕ) : Endo (m + 2) := Op.site tag (Fin.last (m + 1))

theorem last_tail (m : ℕ) : last (m + 1) = tail (m + 2) (last m) := by
  change Op.site tag _ = Op.embed (within 1 _) (Op.site tag _)
  rw [embed_site]
  congr 1
  ext
  change m + 1 + 1 = 1 + (m + 1)
  omega

theorem last_comm (m : ℕ) (A : Bond) :
    Commute (last (m + 1)) (front (m + 1) A) := by
  change Commute (Op.site tag (Fin.last (m + 2))) (Op.embed (within 0 _) A)
  apply commute_site_embed
  intro j e
  have g := congrArg Fin.val e
  change 0 + j.val = m + 2 at g
  omega

theorem last_passive (m : ℕ) : Passive (last m) := by
  unfold Passive
  rw [← last_tail]
  exact (last_comm _ _).symm

theorem last_diagonal :
    last 0 = Matrix.diagonal (fun s : Config 2 => if s 1 = 2 then (1 : ℂ) else 0) := by
  ext s t
  have same : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h, e⟩; funext i; fin_cases i <;> assumption
  change Op.site tag (1 : Fin 2) s t = _
  simp only [Op.site, Op.tensor_apply, Fin.prod_univ_two, tag, Matrix.diagonal_apply, same]
  generalize s 1 = j, t 1 = k
  fin_cases j <;> fin_cases k <;> simp [Matrix.one_apply]

theorem last_L : Commute (last 0) L := by
  change Commute (Op.site tag (1 : Fin 2)) (Op.site V (0 : Fin 2))
  rw [Commute, SemiconjBy, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext i
  fin_cases i <;> simp

theorem marked_start : Passive ⁅last 0, H⁆ := by
  have e : H = K + K + L + R + (-2 * (3 : ℂ)) • (1 : Bond) := rfl
  have q : Commute (last 0) ((-2 * (3 : ℂ)) • (1 : Bond)) := (Commute.one_right _).smul_right _
  rw [e, lie_add, lie_add, lie_add, last_L.lie_eq, add_zero, q.lie_eq, add_zero]
  have hk := frontK 0
  have hr := frontR 0
  rw [front_zero] at hk hr
  have p := passive_add (passive_add hk hk) hr
  rw [← lie_add]
  have l := last_passive 0
  unfold Passive at *
  rw [Ring.lie_def, map_sub, map_mul, map_mul]
  exact (l.mul_right p).sub_right (p.mul_right l)

theorem marked_initial : ⁅last 0, H⁆ ![1, 2] ![0, 0] = 2 := by
  rw [Ring.lie_def, last_diagonal, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal]
  have e : (![1, 2] : Config 2) ≠ ![0, 0] := by decide
  norm_num [H, Clock.start, TL.derivative, Clock.interaction, Clock.cycle, Clock.act,
    Clock.up, Clock.down, Clock.field, Op.site, Op.tensor_apply, Fin.prod_univ_two, e]

theorem marked_one : ⁅last 0, coeff 1 (W 0)⁆ = 0 := by
  rw [W1]
  exact ((Commute.one_right _).smul_right _).lie_eq

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
