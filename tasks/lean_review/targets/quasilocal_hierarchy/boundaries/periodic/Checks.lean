import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Basic
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

open Lean4QIntegrability Lean4QIntegrability.QuasilocalHierarchy

namespace ReviewChecks

def refApplicable : PhysicalChainFamily .periodic → Prop :=
  fun H : PhysicalChainFamily .periodic =>
  (∀ (M : ℕ), ∃ (L : ℕ), L ∈ H.sizes ∧ M ≤ L) ∧
  (∀ (L : ℕ) (hL : L ∈ H.sizes), Matrix.IsHermitian (H.hamiltonian L hL)) ∧
  2 ≤ H.dim ∧
  (∀ (L : ℕ) (hL : L ∈ H.sizes), Nonempty (H.Basis L hL) ∧ H.ShiftInvariant L hL ∧ (∀ (hf : H.labels L hL = Physical.Labels.full), ∀ (i : Fin L → Fin H.dim) (j : H.Basis L hL), H.J L hL i j = (1 : Matrix (Fin L → Fin H.dim) (Fin L → Fin H.dim) ℂ) i (cast (congrArg Physical.Basis hf) j)))

def refProperty : PhysicalChainFamily .periodic → Prop :=
  fun H : PhysicalChainFamily .periodic => ∀ (n : ℕ), 1 ≤ n → H.Charges n

theorem propertyIff (H : PhysicalChainFamily .periodic) : periodic.property H ↔ refProperty H :=
  Iff.rfl

/-- The frozen predicate checks columns only for the plain full label. A
selected subtype can have full image as well. -/
def selectedIdentity (H : PhysicalChainFamily .periodic) : Prop :=
  ∀ L (hL : L ∈ H.sizes), H.labels L hL ≠ .full → Physical.projector (H.J L hL) = 1 →
    H.J L hL = (1 : Op (Fin H.dim) (Fin L)).submatrix id (basisWord (H.labels L hL))

theorem fullImageOfEquiv (H : PhysicalChainFamily .periodic) (L : ℕ) (hL : L ∈ H.sizes)
    (e : H.Basis L hL ≃ (Fin L → Fin H.dim)) : Physical.projector (H.J L hL) = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (A := (H.J L hL).conjTranspose) (B := H.J L hL) e).mp
    (H.isometry L hL)

theorem wordCast {d L : ℕ} {labels : Physical.Labels d L} (hf : labels = .full)
    (j : Physical.Basis labels) :
    basisWord labels j = cast (congrArg Physical.Basis hf) j := by
  subst labels
  rfl

theorem applicableIff (H : PhysicalChainFamily .periodic) :
    periodic.applicable H ↔ refApplicable H ∧ selectedIdentity H := by
  change Applicable H ↔ _
  constructor
  · rintro ⟨sizes, herm, dim, scope⟩
    refine ⟨⟨sizes, herm, dim, fun L hL => ⟨(scope L hL).1, (scope L hL).2.1, ?_⟩⟩,
      fun L hL _ => (scope L hL).2.2⟩
    intro hf i j
    have full := fullImageOfEquiv H L hL (Equiv.cast (congrArg Physical.Basis hf))
    rw [(scope L hL).2.2 full, Matrix.submatrix_apply, wordCast hf, id_eq]
    rfl
  · rintro ⟨⟨sizes, herm, dim, scope⟩, extra⟩
    refine ⟨sizes, herm, dim, fun L hL => ⟨(scope L hL).1, (scope L hL).2.1, ?_⟩⟩
    by_cases hf : H.labels L hL = .full
    · intro _
      ext i j
      rw [Matrix.submatrix_apply, wordCast hf]
      exact (scope L hL).2.2 hf i j
    · exact extra L hL hf

/-- This premise permits proper constrained images at other lengths. -/
theorem applicableIffCanonical (H : PhysicalChainFamily .periodic)
    (canonical : ∀ L (hL : L ∈ H.sizes), Physical.projector (H.J L hL) = 1 →
      H.labels L hL = .full) : periodic.applicable H ↔ refApplicable H :=
  (applicableIff H).trans (and_iff_left (fun L hL ne full =>
    False.elim (ne (canonical L hL full))))

abbrev AllWords (L : ℕ) := {_x : Fin L → Fin 2 // True}

noncomputable def minusColumns (L : ℕ) : Matrix (Fin L → Fin 2) (AllWords L) ℂ :=
  -((1 : Op (Fin 2) (Fin L)).submatrix id Subtype.val)

/-- Use every word, but give each corresponding computational column a minus sign. -/
noncomputable def selectedMinus : PhysicalChainFamily .periodic where
  dim := 2
  sizes := {L | 0 < L}
  positive _ h := h
  labels _ _ := .selected (fun _ => True) inferInstance
  J L _ := minusColumns L
  isometry L _ := by
    change (minusColumns L).conjTranspose * minusColumns L = (1 : Matrix (AllWords L) (AllWords L) ℂ)
    ext x y
    simp [minusColumns, Matrix.mul_apply, Matrix.one_apply, Subtype.val_inj]
  hamiltonian _ _ := 0

theorem minusFull (L : ℕ) (hL : L ∈ selectedMinus.sizes) :
    Physical.projector (selectedMinus.J L hL) = 1 := by
  apply fullImageOfEquiv
  exact (⟨Subtype.val, fun x => ⟨x, trivial⟩, fun _ => rfl, fun _ => rfl⟩ :
    AllWords L ≃ (Fin L → Fin 2))

theorem selectedCounterexample : refApplicable selectedMinus ∧ ¬ periodic.applicable selectedMinus := by
  refine ⟨⟨fun M => ⟨M + 1, Nat.zero_lt_succ M, Nat.le_succ M⟩, fun _ _ => Matrix.isHermitian_zero,
    le_rfl, fun L hL => ⟨⟨(⟨fun _ => 0, trivial⟩ : AllWords L)⟩, ?_, ?_⟩⟩, ?_⟩
  · unfold PhysicalChainFamily.ShiftInvariant
    rw [minusFull]
    exact Commute.one_left _
  · intro hf
    cases hf
  · intro scope
    have eq := (scope.2.2.2 1 Nat.zero_lt_one).2.2 (minusFull 1 Nat.zero_lt_one)
    change minusColumns 1 = (1 : Op (Fin 2) (Fin 1)).submatrix id
      (Subtype.val : AllWords 1 → (Fin 1 → Fin 2)) at eq
    let x : Fin 1 → Fin 2 := fun _ => 0
    have entry := Matrix.ext_iff.mpr eq x ⟨x, trivial⟩
    change -((1 : Op (Fin 2) (Fin 1)) x x) = (1 : Op (Fin 2) (Fin 1)) x x at entry
    rw [Matrix.one_apply_eq] at entry
    norm_num at entry

end ReviewChecks
