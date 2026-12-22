module

public import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Qutrit.Trace
public import Lean4QIntegrability.Core.Physical.Adapters

@[expose] public section

namespace Lean4QIntegrability.QuasilocalHierarchy.Qutrit
noncomputable section

def ordinary : ChainFamily .periodic where
  dim := 3
  sizes := {L | 0 < L}
  positive _ h := h
  hamiltonian L _ := Matrix.diagonal (total L 0)

abbrev chain := ordinary.toPhysical

/-- The sum of all translates of `Z₀ Zₐ₊₁`, with energy at `a = 0`. -/
def charge (a : ℕ) : chain.OperatorFamily :=
  fun L _ => Matrix.diagonal (total L a)

variable {L : ℕ}

theorem diagonal_hermitian (f : Word L → ℂ) (real : ∀ x, star (f x) = f x) :
    (Matrix.diagonal f).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  by_cases h : x = y
  · subst y
    rw [Matrix.diagonal_apply_eq, real]
  · rw [Matrix.diagonal_apply_ne _ (Ne.symm h), Matrix.diagonal_apply_ne _ h, star_zero]

theorem hermitian (a L : ℕ) (hL : L ∈ chain.sizes) : (charge a L hL).IsHermitian :=
  diagonal_hermitian (total L a) (total_real a)

theorem commute (a b L : ℕ) (hL : L ∈ chain.sizes) :
    Commute (charge a L hL) (charge b L hL) := by
  change Matrix.diagonal (total L a) * Matrix.diagonal (total L b) =
    Matrix.diagonal (total L b) * Matrix.diagonal (total L a)
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  exact mul_comm _ _

theorem trace_diagonal (f : Word L → ℂ) :
    Physical.normalizedTrace (Matrix.diagonal f) = mean f := by
  rw [Physical.normalizedTrace, Matrix.trace_diagonal]
  rfl

theorem centered_diagonal {f : Word L → ℂ} (hf : mean f = 0) :
    Physical.centered (Matrix.diagonal f) = Matrix.diagonal f := by
  rw [Physical.centered, trace_diagonal, hf, zero_smul, sub_zero]

private def pull (j : ℕ) (x : Word L) : Word L := fun i => x (Chain.offset i j)

private theorem translated (hL : 0 < L) (j : ℕ) (f : Word L → ℂ) :
    Chain.translation 3 hL ^ j * Matrix.diagonal f *
      (Chain.translation 3 hL ^ j).conjTranspose = Matrix.diagonal (fun x => f (pull j x)) := by
  let U := Chain.translation 3 hL
  have move : U ^ j * Matrix.diagonal f = Matrix.diagonal (fun x => f (pull j x)) * U ^ j := by
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Chain.translation_pow_apply]
    change (if pull j x = y then 1 else 0 : ℂ) * f y =
      f (pull j x) * (if pull j x = y then 1 else 0)
    split <;> simp_all
  obtain ⟨left, right⟩ := Chain.translation_unitary 3 hL
  have comm : Commute U U.conjTranspose := right.trans left.symm
  rw [move, Matrix.mul_assoc, Matrix.conjTranspose_pow, ← comm.mul_pow, right, one_pow,
    Matrix.mul_one]

private theorem total_shift (hL : 0 < L) (a j : ℕ) (x : Word L) :
    total L a (pull j x) = total L a x := by
  let : NeZero L := ⟨hL.ne'⟩
  let e := Equiv.addRight (Fin.ofNat L j)
  have eApply (i : Fin L) : e i = Chain.offset i j := by
    apply Fin.ext
    exact Nat.add_mod_mod i.val j L
  apply Fintype.sum_equiv e
  intro i
  simp only [pair, pull, eApply, offset_add, Nat.add_comm (a + 1) j]

theorem centeredCharge (a : ℕ) (hL : L ∈ chain.sizes) (ha : a + 1 < L) :
    chain.centeredPerSite (charge a) L hL = (L : ℂ)⁻¹ • Matrix.diagonal (total L a) := by
  exact congrArg (fun A : Op (Fin 3) (Fin L) => (L : ℂ)⁻¹ • A)
    (centered_diagonal (mean_total a ha))

theorem average_fixed (a : ℕ) (hL : L ∈ chain.sizes) (ha : a + 1 < L) :
    chain.translationAverage L hL (chain.centeredPerSite (charge a) L hL) =
      chain.centeredPerSite (charge a) L hL := by
  rw [centeredCharge a hL ha]
  have pos : 0 < L := hL
  have T : chain.translation L hL = Chain.translation 3 pos :=
    ordinary.toPhysical_compress L hL _
  unfold PhysicalChainFamily.translationAverage
  rw [T]
  change (L : ℂ)⁻¹ • (∑ j ∈ Finset.range L,
    Chain.translation 3 pos ^ j * ((L : ℂ)⁻¹ • Matrix.diagonal (total L a)) *
      (Chain.translation 3 pos ^ j).conjTranspose) = (L : ℂ)⁻¹ • Matrix.diagonal (total L a)
  have fix (j : ℕ) : (fun x : Word L => total L a (pull j x)) = total L a :=
    funext (total_shift pos a j)
  simp only [Matrix.mul_smul, Matrix.smul_mul, translated, fix, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  exact Nat.cast_ne_zero.mpr (show 0 < L from hL).ne'

/-- Averaging a single pair at distance `a + 1` produces the centered charge per site. -/
theorem average_pair (a : ℕ) (hL : L ∈ chain.sizes) (ha : a + 1 < L) :
    let i : Fin L := ⟨0, hL⟩
    chain.translationAverage L hL (Matrix.diagonal (pair i (Chain.offset i (a + 1)))) =
      chain.centeredPerSite (charge a) L hL := by
  intro i
  rw [centeredCharge a hL ha]
  have pos : 0 < L := hL
  have T : chain.translation L hL = Chain.translation 3 pos :=
    ordinary.toPhysical_compress L hL _
  unfold PhysicalChainFamily.translationAverage
  rw [T, Finset.sum_range]
  congr 1
  change (∑ j : Fin L, Chain.translation 3 pos ^ j.val *
    Matrix.diagonal (pair i (Chain.offset i (a + 1))) *
      (Chain.translation 3 pos ^ j.val).conjTranspose) = Matrix.diagonal (total L a)
  have offset (j : Fin L) : Chain.offset i j.val = j :=
    Fin.ext (by simp [i, Nat.mod_eq_of_lt j.isLt])
  have step (j : Fin L) (x : Word L) :
      pair i (Chain.offset i (a + 1)) (pull j.val x) = pair j (Chain.offset j (a + 1)) x := by
    simp only [pair, pull, offset_add, Nat.add_comm (a + 1) j.val]
    rw [← offset_add, offset]
  ext x y
  rw [Matrix.sum_apply]
  simp only [translated]
  by_cases h : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq, step, total]
  · simp [Matrix.diagonal_apply_ne _ h]

end
end Lean4QIntegrability.QuasilocalHierarchy.Qutrit
