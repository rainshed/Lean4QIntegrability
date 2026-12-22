module

public import Lean4QIntegrability.Core.Blockade.RingPair

/-! # Independence of a complex current and the energy -/

@[expose] public section

namespace Lean4QIntegrability.BlockadeFamily
noncomputable section

open Blockade Physical Locality Filter

variable {H : BlockadeFamily .periodic}

/-- A complex current can be used before choosing a Hermitian component.
One of its two components is nontrivial at arbitrarily large lengths. -/
theorem charges_one_of_ring_current (X : H.toPhysical.OperatorFamily)
    (energy : H.CenteredRingSum H.toPhysical.hamiltonian)
    (fixed : H.EventuallyRingSum X)
    (self : ∀ L hL, (H.hamiltonian L hL).IsHermitian)
    (comm : ∀ᶠ L in H.toPhysical.lengthFilter,
      Commute (H.toPhysical.hamiltonian L.val L.property) (X L.val L.property))
    (nonscalar : ∀ᶠ L in H.toPhysical.lengthFilter, ∀ z : ℂ,
      H.toPhysical.hamiltonian L.val L.property ≠ z • 1)
    (extra : ∃ᶠ L in H.toPhysical.lengthFilter,
      X L.val L.property ∉ trivialCharges (H.toPhysical.hamiltonian L.val L.property)) :
    H.toPhysical.Charges 1 := by
  let R : H.toPhysical.OperatorFamily := fun L hL => X L hL + (X L hL).conjTranspose
  let I : H.toPhysical.OperatorFamily :=
    fun L hL => Complex.I • (X L hL - (X L hL).conjTranspose)
  obtain ⟨k, D, rep⟩ := fixed
  have adj : ∀ᶠ L in H.toPhysical.lengthFilter,
      Commute (H.toPhysical.hamiltonian L.val L.property)
        (X L.val L.property).conjTranspose := by
    filter_upwards [comm] with L e
    have a := congrArg Matrix.conjTranspose e.eq
    have herm : (H.toPhysical.hamiltonian L.val L.property).IsHermitian := self _ _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, herm.eq] at a
    exact a.symm
  by_cases re : ∃ᶠ L in H.toPhysical.lengthFilter,
      R L.val L.property ∉ trivialCharges (H.toPhysical.hamiltonian L.val L.property)
  · have real : H.EventuallyRingSum R := by
      refine ⟨k, D + D.conjTranspose, ?_⟩
      filter_upwards [rep] with L h
      obtain ⟨fit, e⟩ := h
      refine ⟨fit, ?_⟩
      rw [ringSum_add, ringSum_conjTranspose, ← e]
      rfl
    refine charges_one_of_centeredRingSums R energy real.centeredRingSum self ?_ ?_
      nonscalar re
    · intro L hL
      rw [Matrix.IsHermitian]
      simp only [R, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    · exact (comm.and adj).mono fun _ h => h.1.add_right h.2
  have imag : H.EventuallyRingSum I := by
    refine ⟨k, Complex.I • (D - D.conjTranspose), ?_⟩
    filter_upwards [rep] with L h
    obtain ⟨fit, e⟩ := h
    refine ⟨fit, ?_⟩
    rw [ringSum_smul, ringSum_sub, ringSum_conjTranspose, ← e]
    rfl
  refine charges_one_of_centeredRingSums I energy imag.centeredRingSum self ?_ ?_ nonscalar ?_
  · intro L hL
    simp only [I, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub]
  · exact (comm.and adj).mono fun _ h => (h.1.sub_right h.2).smul_right _
  · apply (extra.and_eventually (not_frequently.mp re)).mono
    intro L h low
    have plus := not_not.mp h.2
    have diff := (Submodule.smul_mem_iff _ Complex.I_ne_zero).mp low
    apply h.1
    apply (Submodule.smul_mem_iff _ (two_ne_zero : (2 : ℂ) ≠ 0)).mp
    rw [two_smul]
    simpa only [R, sub_eq_add_neg, add_add_add_comm (X L.val L.property)
      (X L.val L.property).conjTranspose (X L.val L.property),
      add_neg_cancel, add_zero] using Submodule.add_mem _ plus diff

end
end Lean4QIntegrability.BlockadeFamily
