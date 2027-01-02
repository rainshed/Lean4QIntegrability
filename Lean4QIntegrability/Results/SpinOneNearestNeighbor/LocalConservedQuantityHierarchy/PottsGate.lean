module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.ClockSolution
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainQuadratic
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCayley
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Cayley parametrization for the four-factor clock gate

The block moves are those of `TL.block_braid`, with the middle
parameter carried separately so that no division occurs in the moves.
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

def k : ℂ := -3 / 4

section
variable {M : Type} [Ring M] [Algebra ℂ M]

def lin (A : M) (z : ℂ) := 1 + z • (A + (-(3 / 2 : ℂ)) • (1 : M))

theorem lin_commute {A B : M} (h : Commute A B) (x y : ℂ) :
    Commute (lin A x) (lin B y) := by
  have c := h.add_left ((Commute.one_left B).smul_left (-(3/2 : ℂ)))
  have d := c.add_right ((Commute.one_right _).smul_right (-(3/2 : ℂ)))
  exact (Commute.one_left _).add_left
    (((Commute.one_right _).add_right (d.smul_right _)).smul_left _)

private theorem step {A B : M} (h : TL.Neighbors A B 3 3) {x y : ℂ}
    (hd : 1 + k * x * y ≠ 0) :
    lin A y * lin B (join k x y) * lin A x = lin B x * lin A (join k x y) * lin B y := by
  have t (m : ℂ) :
      lin A y * lin B m * lin A x =
      lin B x * lin A m * lin B y + (x + y - m * (1 + k * x * y)) • (A - B) := by
    simp only [k, lin, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      h.aa, h.bb, h.aba, h.bab]
    module
  have e : join k x y * (1 + k * x * y) = x + y := div_mul_cancel₀ _ hd
  rw [t, e, sub_self, zero_smul, add_zero]
end

section
variable {M : Type} [Monoid M]
private theorem attach {a b c d e f : M} (h : a * b * c = d * e * f) (z : M) :
    a * (b * (c * z)) = d * (e * (f * z)) := by
  simpa only [mul_assoc] using congrArg (fun u => u * z) h

private theorem concatenate (a b c d e : ℂ → M) (x y t : ℂ)
    (h₁₃ : ∀ u v, Commute (a u) (c v)) (h₁₄ : ∀ u v, Commute (a u) (d v))
    (h₁₅ : ∀ u v, Commute (a u) (e v)) (h₂₄ : ∀ u v, Commute (b u) (d v))
    (h₂₅ : ∀ u v, Commute (b u) (e v)) (h₃₅ : ∀ u v, Commute (c u) (e v))
    (h₂₁ : b x * a t * b y = a y * b t * a x)
    (h₃₂ : c x * b t * c y = b y * c t * b x)
    (h₄₃ : d x * c t * d y = c y * d t * c x)
    (h₅₄ : e x * d t * e y = d y * e t * d x) :
    TL.block c d e x * TL.block a b c t * TL.block c d e y =
    TL.block a b c y * TL.block c d e t * TL.block a b c x := by
  let m := t
  apply (show ∀ a b : M, a * 1 = b * 1 → a = b by simp)
  simp only [TL.block, mul_assoc]
  rw [(h₂₄ m x).symm.left_comm, (h₂₅ m x).symm.left_comm,
    (h₁₄ m x).symm.left_comm, (h₁₅ m x).symm.left_comm,
    (h₂₄ m y).left_comm, attach h₄₃]
  rw [(h₃₅ y x).symm.left_comm, (h₁₃ m y).left_comm, attach h₃₂,
    (h₂₄ y x).symm.left_comm, attach h₃₂]
  rw [(h₂₄ y m).symm.left_comm, (h₂₅ y x).symm.left_comm,
    (h₂₅ x y).left_comm, (h₃₅ m y).left_comm, (h₂₄ x y).left_comm, attach h₂₁]
  rw [(h₁₃ y m).symm.left_comm, (h₁₄ y x).symm.left_comm, attach h₅₄,
    (h₁₄ x y).left_comm, (h₂₄ m y).left_comm, (h₁₅ x m).left_comm]
  rw [attach h₄₃, attach h₄₃, (h₁₃ x y).left_comm, (h₃₅ y m).symm.left_comm,
    (h₁₄ x m).left_comm, attach h₃₂]
  rw [(h₂₄ y m).symm.left_comm, (h₂₅ x m).left_comm, (h₂₄ x m).left_comm]
end

def four (V : TL.Local) (A : Bond) : Gate :=
  linearGate (centered A 3) * linearGate (centered (Op.site V 0) 3) *
    linearGate (centered (Op.site V 1) 3) * linearGate (centered A 3)

theorem spec_mul (A B : Gate) (z : ℂ) :
    specialize (A * B) z = specialize A z * specialize B z := Matrix.map_mul

theorem evaluation (V : TL.Local) (A : Bond) (z : ℂ) :
    specialize (four V A) z =
    TL.block (lin (Op.site V 0)) (lin A) (lin (Op.site V 1)) z := by
  simp only [four, spec_mul, linear_eval, centered, TL.block, lin]

theorem law {V : TL.Local} {A : Bond}
    (left : TL.Neighbors (Op.site V 0) A 3 3) (right : TL.Neighbors (Op.site V 1) A 3 3)
    (comm : Commute (leftBond A) (rightBond A)) :
    Law (four V A) k (fun _ => True) := by
  intro x y _ _ _ hd
  let e := Chain.shift (0 : Fin 3) (by decide : 2 ≤ 3)
  let f := Chain.shift (1 : Fin 3) (by decide : 2 ≤ 3)
  have gap₁ : Commute (Op.site V (0 : Fin 3)) (rightBond A) :=
    commute_site_embed f V A (by decide)
  have gap₂ : Commute (leftBond A) (Op.site V (2 : Fin 3)) :=
    (commute_site_embed e V A (i := 2) (by decide)).symm
  have h₁ := left.embed e
  have h₂ := right.embed e
  have h₃ := left.embed f
  have h₄ := right.embed f
  simp only [embed_site] at h₁ h₂ h₃ h₄
  have h := concatenate (lin (Op.site V (0 : Fin 3))) (lin (leftBond A))
    (lin (Op.site V (1 : Fin 3))) (lin (rightBond A))
    (lin (Op.site V (2 : Fin 3))) y x (join k x y)
    (lin_commute (TL.sites _ _ _)) (lin_commute gap₁) (lin_commute (TL.sites _ _ _))
    (lin_commute comm) (lin_commute gap₂) (lin_commute (TL.sites _ _ _))
    (step h₁.swap hd) (step h₂ hd) (step h₃.swap hd) (step h₄ hd)
  simp only [Braid, evaluation, TL.block, lin, mul_assoc, leftBond, rightBond, Op.embed_mul, Op.embed_add,
    Op.embed_smul, Op.embed_one, embed_site]
  simp only [TL.block, lin, mul_assoc] at h
  exact h.symm

abbrev K := Clock.interaction
abbrev V := Clock.field
abbrev P := four V K

theorem value : specialize P 0 = 1 := by
  simp [P, evaluation, TL.block, lin]

theorem regularP : regular P := regular_of_value value

theorem starK : K.conjTranspose = K := by
  ext s t
  simp only [Matrix.conjTranspose_apply, K, Clock.interaction, Clock.cycle, Matrix.of_apply,
    Clock.act, smul_eq_mul, one_mul, star_add]
  generalize s 0 = i, s 1 = j, t 0 = a, t 1 = b
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [Clock.up, Clock.down]

theorem starV (i : Fin 2) : (Op.site V i).conjTranspose = (Op.site V i) := by
  ext s t
  simp only [Matrix.conjTranspose_apply, Op.site, Op.tensor_apply, V, Clock.field,
    Fin.prod_univ_two]
  have r (x : Site) : star (![0, 3, 0] x : ℂ) = ![0, 3, 0] x := by fin_cases x <;> simp
  fin_cases i <;>
    simp [Matrix.diagonal_apply, Matrix.one_apply, eq_comm, ← starRingEnd_apply] <;>
    split_ifs <;> simp_all

theorem separate : Commute (Op.site V (0 : Fin 2)) (Op.site V (1 : Fin 2)) := by
  rw [Commute, SemiconjBy, Op.site, Op.site, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext i
  fin_cases i <;> simp

theorem compatibleP : Compatible P := by
  apply (law (V := V) (A := K) (Clock.neighbors 0) (Clock.neighbors 1)
    (Clock.commute 1 1 1 1 1 1)).compatible value
  · exact Filter.Eventually.of_forall (fun _ => trivial)
  · apply Filter.Eventually.of_forall
    intro z
    have adj (A : Bond) (h : A.conjTranspose = A) :
        (lin A (-star z)).conjTranspose = lin A (-z) := by
      simp [lin,h]
    simp only [evaluation, TL.block, Matrix.conjTranspose_mul,
      adj K starK, adj _ (starV _), mul_assoc]
    rw [(lin_commute separate _ _).symm.left_comm]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
