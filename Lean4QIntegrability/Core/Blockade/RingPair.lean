module

public import Lean4QIntegrability.Core.Blockade.CenteredRingSum
public import Lean4QIntegrability.Core.LocalCharge.Dimension
import Mathlib.Tactic.FinCases

/-! # A single extra charge from a fixed current -/

@[expose] public section

namespace Lean4QIntegrability.BlockadeFamily
noncomputable section

open Blockade Physical Locality Filter

variable {H : BlockadeFamily .periodic}

private theorem pair_ne_scalar {E : Type*} [Ring E] [Algebra ℂ E]
    {A Q : E} (energy : ∀ z : ℂ, A ≠ z • 1) (extra : Q ∉ trivialCharges A)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (z : ℂ) : (v 0 : ℂ) • A + (v 1 : ℂ) • Q ≠ z • 1 := by
  intro eq
  by_cases h : (v 1 : ℂ) = 0
  · rw [h, zero_smul, add_zero] at eq
    have nz : (v 0 : ℂ) ≠ 0 := by
      intro e
      apply hv
      funext i
      fin_cases i
      · exact Complex.ofReal_eq_zero.mp e
      · exact Complex.ofReal_eq_zero.mp h
    apply energy ((v 0 : ℂ)⁻¹ * z)
    rw [mul_smul, ← eq, inv_smul_smul₀ nz]
  apply extra
  apply (Submodule.smul_mem_iff _ h).mp
  refine mem_trivialCharges.mpr ⟨z, -(v 0 : ℂ), ?_⟩
  rw [← eq, neg_smul]
  abel

/-- Two quasilocal directions are independent if the energy is
eventually non-scalar and the second direction is frequently nontrivial.
Both representatives admit length-dependent scalar terms. -/
theorem charges_one_of_centeredRingSums (Q : H.toPhysical.OperatorFamily)
    (energy : H.CenteredRingSum H.toPhysical.hamiltonian)
    (fixed : H.CenteredRingSum Q)
    (self : ∀ L hL, (H.hamiltonian L hL).IsHermitian)
    (herm : ∀ L hL, (Q L hL).IsHermitian)
    (comm : ∀ᶠ L in H.toPhysical.lengthFilter,
      Commute (H.toPhysical.hamiltonian L.val L.property) (Q L.val L.property))
    (nonscalar : ∀ᶠ L in H.toPhysical.lengthFilter, ∀ z : ℂ,
      H.toPhysical.hamiltonian L.val L.property ≠ z • 1)
    (extra : ∃ᶠ L in H.toPhysical.lengthFilter,
      Q L.val L.property ∉ trivialCharges (H.toPhysical.hamiltonian L.val L.property)) :
    H.toPhysical.Charges 1 := by
  let X : Fin 2 → H.toPhysical.OperatorFamily := ![H.toPhysical.hamiltonian, Q]
  have rep : ∀ i, H.CenteredRingSum (X i) := by
    intro i
    fin_cases i
    · exact energy
    · exact fixed
  have symm : ∀ i L hL, (X i L hL).IsHermitian := by
    intro i
    fin_cases i
    · exact self
    · exact herm
  obtain ⟨B, beyond⟩ := (H.toPhysical.eventually_length_iff _).mp comm
  refine ⟨X, B, symm, rfl, fun i => (rep i).ql, ?_, ?_⟩
  · intro L hL large i j
    fin_cases i <;> fin_cases j
    · exact Commute.refl _
    · exact beyond L hL large
    · exact (beyond L hL large).symm
    · exact Commute.refl _
  · intro v hv
    refine (CenteredRingSum.realCombination rep v).positiveVariance
      (PhysicalChainFamily.realCombination_hermitian symm v) ?_
    apply (extra.and_eventually nonscalar).mono
    intro L h z
    rw [PhysicalChainFamily.realCombination, Fin.sum_univ_two]
    exact pair_ne_scalar h.2 h.1 hv z

end
end Lean4QIntegrability.BlockadeFamily
