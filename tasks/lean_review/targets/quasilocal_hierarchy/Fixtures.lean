import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Basic

open Lean4QIntegrability Lean4QIntegrability.QuasilocalHierarchy
namespace ReviewChecks
noncomputable section

abbrev Word (L : ℕ) := Fin L → Fin 2

/-- All words at length one. At every other length only the vacuum survives. -/
def keep (L : ℕ) (x : Word L) : Prop := L = 1 ∨ x = fun _ => 0

instance (L : ℕ) : DecidablePred (keep L) := fun x => by
  unfold keep
  infer_instance

abbrev Selected (L : ℕ) := {x : Word L // keep L x}

def columns (L : ℕ) : Matrix (Word L) (Selected L) ℂ :=
  (1 : Op (Fin 2) (Fin L)).submatrix id Subtype.val

theorem columnsIsometry (L : ℕ) : (columns L).conjTranspose * columns L = 1 := by
  ext x y
  simp [columns, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, Subtype.val_inj]

theorem projection (L : ℕ) (x y : Word L) :
    Physical.projector (columns L) x y = if keep L x ∧ x = y then 1 else 0 := by
  unfold Physical.projector
  rw [Matrix.mul_apply]
  by_cases hx : keep L x
  · let i : Selected L := ⟨x, hx⟩
    rw [Finset.sum_eq_single i]
    · by_cases hxy : x = y
      · subst y
        simp [columns, i, Matrix.one_apply, hx]
      · simp [columns, i, Matrix.one_apply, hx, hxy, Ne.symm hxy]
    · intro j _ hji
      have ne : x ≠ j.val := fun eq => hji (Subtype.ext eq.symm)
      simp [columns, Matrix.one_apply, ne]
    · simp
  · simp only [hx, false_and, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i _
    have ne : x ≠ i.val := fun eq => hx (eq.symm ▸ i.property)
    simp [columns, Matrix.one_apply, ne]

/-- A negative sign on the selected vacuum is allowed. When `bad` is true it is
also placed on the full ring of length one, where the identity is required. -/
def inclusion (bad : Bool) (L : ℕ) : Matrix (Word L) (Selected L) ℂ :=
  if bad = true ∨ L ≠ 1 then -(columns L) else columns L

theorem inclusionIsometry (bad : Bool) (L : ℕ) :
    (inclusion bad L).conjTranspose * inclusion bad L = 1 := by
  unfold inclusion
  split <;> simp [columnsIsometry]

theorem projectionEq (bad : Bool) (L : ℕ) :
    Physical.projector (inclusion bad L) = Physical.projector (columns L) := by
  unfold inclusion
  split <;> simp [Physical.projector]

def mixed (bad : Bool) : PhysicalChainFamily .periodic where
  dim := 2
  sizes := {L | 0 < L}
  positive _ h := h
  labels L _ := .selected (keep L) inferInstance
  J L _ := inclusion bad L
  isometry := fun L _ => inclusionIsometry bad L
  hamiltonian _ _ := 0

theorem fullAtOne (bad : Bool) : Physical.projector (inclusion bad 1) = 1 := by
  rw [projectionEq]
  ext x y
  simp [projection, Matrix.one_apply, keep]

theorem properLater (bad : Bool) (L : ℕ) (hL : 0 < L) (hne : L ≠ 1) :
    Physical.projector (inclusion bad L) ≠ 1 := by
  intro eq
  rw [projectionEq] at eq
  let x : Word L := fun _ => 1
  have notVacuum : x ≠ fun _ => 0 := fun h =>
    (by decide : (1 : Fin 2) ≠ 0) (congrFun h ⟨0, hL⟩)
  have entry := congrArg (fun A : Op (Fin 2) (Fin L) => A x x) eq
  simp [projection, keep, hne, notVacuum] at entry

theorem mixedShift (bad : Bool) (L : ℕ) (hL : L ∈ (mixed bad).sizes) :
    (mixed bad).ShiftInvariant L hL := by
  let : NeZero L := ⟨(show 0 < L from hL).ne'⟩
  let e := Chain.shiftWord 2 L
  change Commute (Physical.projector (inclusion bad L))
    (e.toPEquiv.toMatrix : Op (Fin 2) (Fin L))
  rw [projectionEq, commute_iff_eq, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  obtain ⟨z, rfl⟩ := e.surjective y
  have invariant : keep L (e x) ↔ keep L x := by
    have fixed : e (fun _ => 0) = (fun _ => 0) := rfl
    exact or_congr_right (by
      exact ⟨fun eq => e.injective (eq.trans fixed.symm), fun eq => (congrArg e eq).trans fixed⟩)
  simp only [Matrix.submatrix_apply, id_eq, e.symm_apply_apply, projection, invariant,
    e.injective.eq_iff]

theorem mixedUnbounded (bad : Bool) : ∀ m : ℕ, ∃ L ∈ (mixed bad).sizes, m ≤ L :=
  fun m => ⟨m + 1, Nat.zero_lt_succ m, Nat.le_succ m⟩

theorem mixedNonempty (bad : Bool) (L : ℕ) (hL : L ∈ (mixed bad).sizes) :
    Nonempty ((mixed bad).Basis L hL) :=
  ⟨(⟨fun _ => 0, Or.inr rfl⟩ : Selected L)⟩

theorem nonidentity : inclusion true 1 ≠ columns 1 := by
  intro eq
  let x : Word 1 := fun _ => 0
  let i : Selected 1 := ⟨x, Or.inl rfl⟩
  have entry := congrArg (fun A : Matrix (Word 1) (Selected 1) ℂ => A x i) eq
  norm_num [inclusion, columns, Matrix.submatrix_apply, Matrix.one_apply, i] at entry

end
end ReviewChecks
