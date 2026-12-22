import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Qutrit.Operators
import Mathlib.Tactic.LinearCombination

open Lean4QIntegrability Lean4QIntegrability.QuasilocalHierarchy
open Filter Topology

namespace ReviewChecks
noncomputable section

/-- The energy is L times the identity on the whole qubit chain. -/
def scalarRing : ChainFamily .periodic where
  dim := 2
  sizes := {L | 0 < L}
  positive _ h := h
  hamiltonian L _ := (L : ℂ) • 1

theorem scalarNoVariance :
    ¬ scalarRing.toPhysical.PositiveVariance scalarRing.toPhysical.hamiltonian :=
  scalarRing.toPhysical.not_positiveVariance_of_scalar
    (fun M => ⟨M + 1, Nat.zero_lt_succ M, Nat.le_succ M⟩)
    (fun _ _ => ⟨fun _ => (0 : Fin 2)⟩) (fun L _ => ⟨L, rfl⟩)

def exceptionOp (L : ℕ) (h : 0 < L) : Op (Fin 3) (Fin L) :=
  if L = 2 then Matrix.diagonal (fun x : Qutrit.Word L => Qutrit.z (x ⟨0, h⟩))
  else Matrix.diagonal (Qutrit.total L 0)

/-- The published three-state system with just one exceptional Hamiltonian. -/
def oneException : ChainFamily .periodic where
  dim := 3
  sizes := {L | 0 < L}
  positive _ h := h
  hamiltonian := exceptionOp

abbrev changed := oneException.toPhysical

theorem exceptionalHermitian (L : ℕ) (h : L ∈ changed.sizes) :
    (changed.hamiltonian L h).IsHermitian := by
  change 0 < L at h
  change (exceptionOp L h).IsHermitian
  unfold exceptionOp
  split
  · exact Qutrit.diagonal_hermitian _ (fun _ => Qutrit.z_real _)
  · exact Qutrit.hermitian 0 L h

theorem conjugateTwo (A : Op (Fin 3) (Fin 2)) (x : Qutrit.Word 2) :
    (Chain.translation 3 (by decide : 0 < 2) * A *
      (Chain.translation 3 (by decide : 0 < 2)).conjTranspose) x x =
      A (Chain.shiftWord 3 2 x) (Chain.shiftWord 3 2 x) := by
  let e := Chain.shiftWord 3 2
  change ((e.toPEquiv.toMatrix : Op (Fin 3) (Fin 2)) * A *
    (e.toPEquiv.toMatrix : Op (Fin 3) (Fin 2)).conjTranspose) x x = A (e x) (e x)
  rw [PEquiv.toMatrix_toPEquiv_mul, Matrix.mul_apply]
  simp [Matrix.conjTranspose_apply, PEquiv.toMatrix_apply, Option.mem_def]

/-- At the input (0,2), translation changes the diagonal Z value from −1 to 1.
The same scalar has been subtracted from both entries by centering. -/
theorem notFixedTwo (A : Op (Fin 3) (Fin 2)) (t : ℂ)
    (diag : ∀ w : Qutrit.Word 2, A w w = (2 : ℂ)⁻¹ * (Qutrit.z (w 0) - t)) :
    ((2 : ℕ) : ℂ)⁻¹ • (∑ j ∈ Finset.range 2, Chain.translation 3 (by decide : 0 < 2) ^ j *
    A * (Chain.translation 3 (by decide : 0 < 2) ^ j).conjTranspose) ≠ A := by
  intro fixed
  let x : Qutrit.Word 2 := ![0, 2]
  have entry := congrArg (fun M : Op (Fin 3) (Fin 2) => M x x) fixed
  simp only [Matrix.smul_apply, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, pow_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply, conjugateTwo, smul_eq_mul, diag, Nat.cast_ofNat] at entry
  change (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * (-1 - t) + (2 : ℂ)⁻¹ * (1 - t)) =
    (2 : ℂ)⁻¹ * (-1 - t) at entry
  have bad : (1 : ℂ) = 0 := by linear_combination 2 * entry
  exact one_ne_zero bad

theorem changedNotFixed (h : 2 ∈ changed.sizes) :
    let A := changed.centeredPerSite changed.hamiltonian 2 h
    changed.translationAverage 2 h A ≠ A := by
  intro A
  let M := Matrix.diagonal (fun w : Qutrit.Word 2 => Qutrit.z (w 0))
  have T : changed.translation 2 h = Chain.translation 3 (by decide : 0 < 2) :=
    oneException.toPhysical_compress 2 h _
  rw [PhysicalChainFamily.translationAverage, T]
  apply notFixedTwo A (Physical.normalizedTrace M)
  intro w
  change (((2 : ℕ) : ℂ)⁻¹ • Physical.centered M) w w = _
  rw [Physical.centered, Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul, mul_one, Nat.cast_ofNat]
  simp only [M, Matrix.diagonal_apply_eq]

end
end ReviewChecks
