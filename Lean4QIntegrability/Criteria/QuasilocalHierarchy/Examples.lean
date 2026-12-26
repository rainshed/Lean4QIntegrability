module

public import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Basic
public import Lean4QIntegrability.Core.Physical.Adapters
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

open Filter Topology

namespace Lean4QIntegrability.QuasilocalHierarchy

variable {H : PhysicalChainFamily .periodic} {m : ℕ}

/-- Ordinary rings use the identity at every length. Translation invariance of the
Hamiltonian itself is not a scope assumption. -/
theorem applicable_toPhysical_iff (C : ChainFamily .periodic) :
    Applicable C.toPhysical ↔
      (∀ M : ℕ, ∃ L ∈ C.sizes, M ≤ L) ∧
      (∀ L (hL : L ∈ C.sizes), (C.hamiltonian L hL).IsHermitian) ∧ 2 ≤ C.dim := by
  constructor
  · exact fun h => ⟨h.1, h.2.1, h.2.2.1⟩
  · rintro ⟨sizes, herm, dim⟩
    refine ⟨sizes, herm, dim, fun L hL => ⟨⟨fun _ => (⟨0, by omega⟩ : Fin C.dim)⟩, ?_, ?_⟩⟩
    · change Commute (Physical.projector (1 : Op (Fin C.dim) (Fin L)))
        (Chain.translation C.dim (C.positive L hL))
      simp [Physical.projector, commute_iff_eq]
    · intro _
      rfl

/-- The real-valued norm bound uses the whole normalized trace of the product. -/
theorem hsSquared_cast {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) :
    (Physical.hsSquared Y : ℂ) = Physical.normalizedTrace (Y.conjTranspose * Y) := by
  apply Complex.conj_eq_iff_re.mp
  rw [← Complex.star_def, ← Physical.normalizedTrace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

/-- For a self-adjoint observable, the centered second moment is real. -/
theorem variancePerSite_cast (A : H.OperatorFamily) (L : H.sizes)
    (hA : (A L.val L.property).IsHermitian) :
    (H.variancePerSite A L : ℂ) =
      Physical.normalizedTrace (Physical.centered (A L.val L.property) ^ 2) / L.val := by
  rw [H.variancePerSite_eq_hsSquared A L hA, Complex.ofReal_div, hsSquared_cast,
    (Physical.centered_hermitian hA).eq, pow_two, Complex.ofReal_natCast]

/-- Either even total counts or even additional counts suffice. -/
theorem of_even_groups (groups : (∀ k : ℕ, 1 ≤ k → H.Charges (2 * k - 1)) ∨
    (∀ k : ℕ, 1 ≤ k → H.Charges (2 * k))) : Satisfies H := by
  intro n hn
  rcases groups with h | h <;> exact (h n hn).mono (by omega)

/-- The real direction of zero limiting variance may depend on the proposed group. -/
theorem not_of_flat_direction (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L) (hm : 1 ≤ m)
    (flat : ∀ (Q : Fin (m + 1) → H.OperatorFamily) (B : ℕ),
      (∀ a L hL, (Q a L hL).IsHermitian) → Q 0 = H.hamiltonian → (∀ a, H.QL (Q a)) →
      (∀ L (hL : L ∈ H.sizes), B ≤ L → ∀ a b, Commute (Q a L hL) (Q b L hL)) →
      ∃ v : Fin (m + 1) → ℝ, v ≠ 0 ∧
        Tendsto (H.variancePerSite (H.realCombination Q v)) H.lengthFilter (𝓝 0)) :
    ¬ Satisfies H := by
  intro h
  obtain ⟨Q, B, herm, first, locality, comm, independent⟩ := h m hm
  obtain ⟨v, hv, limit⟩ := flat Q B herm first locality comm
  exact H.not_positiveVariance_of_limit_zero unbounded limit (independent v hv)

/-- A centered Hilbert–Schmidt norm of smaller order than the square root of the
length rules out thermodynamic independence, even for a finite-size independent group. -/
theorem not_independent_of_small_norm (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    {Q : Fin m → H.OperatorFamily} (a : Fin m)
    (herm : ∀ L hL, (Q a L hL).IsHermitian)
    (small : (fun L : H.sizes => Real.sqrt
      (Physical.hsSquared (Physical.centered (Q a L.val L.property)))) =o[H.lengthFilter]
        fun L : H.sizes => Real.sqrt L.val) : ¬ H.Independent Q := by
  intro h
  apply H.not_positiveVariance_of_limit_zero unbounded _ (h.positiveVariance a)
  have lim := small.tendsto_div_nhds_zero.pow 2
  have eq : H.variancePerSite (Q a) = fun L : H.sizes =>
      (Real.sqrt (Physical.hsSquared (Physical.centered (Q a L.val L.property))) /
        Real.sqrt L.val) ^ 2 := by
    funext L
    rw [H.variancePerSite_eq_hsSquared _ _ (herm _ _), div_pow,
      Real.sq_sqrt (Physical.hsSquared_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [eq]
  simpa using lim

/-- Two different subsequential limits for the same vector contradict the single
limit over all allowed lengths. -/
theorem not_independent_of_two_limits {Q : Fin m → H.OperatorFamily}
    {v : Fin m → ℝ} (hv : v ≠ 0) {f g : ℕ → H.sizes}
    (hf : Tendsto f atTop H.lengthFilter) (hg : Tendsto g atTop H.lengthFilter)
    (one : Tendsto (H.variancePerSite (H.realCombination Q v) ∘ f) atTop (𝓝 1))
    (two : Tendsto (H.variancePerSite (H.realCombination Q v) ∘ g) atTop (𝓝 2)) :
    ¬ H.Independent Q := by
  intro h
  obtain ⟨c, _, lim⟩ := h v hv
  have e1 := tendsto_nhds_unique one (lim.comp hf)
  have e2 := tendsto_nhds_unique two (lim.comp hg)
  exact (by norm_num : (1 : ℝ) ≠ 2) (e1.trans e2.symm)

/-- A seven-site ring uses the three radii zero, one and two. -/
theorem density_at_seven (hL : 7 ∈ H.sizes) (d : H.DensityFamily) :
    H.densitySum d 7 hL =
      H.embedDensity 7 hL 0 (by decide) (d 0 7 hL) +
      (H.embedDensity 7 hL 1 (by decide) (d 1 7 hL) +
        H.embedDensity 7 hL 2 (by decide) (d 2 7 hL)) := by
  change (∑ r : Fin 3, H.embedDensity 7 hL r.val r.isLt (d r.val 7 hL)) = _
  rw [Fin.sum_univ_three, add_assoc]
  rfl

theorem remainder_at_seven (hL : 7 ∈ H.sizes) (d : H.DensityFamily) (A : H.OperatorFamily)
    {B : ℕ} {K ρ : ℝ} (hB : B ≤ 7)
    (bound : ∀ L (hL : L ∈ H.sizes), B ≤ L →
      Physical.hsSquared
        (H.centeredPerSite A L hL - H.translationAverage L hL (H.densitySum d L hL)) ≤
          K * ρ ^ (L / 2)) :
    Physical.hsSquared
      (H.centeredPerSite A 7 hL - H.translationAverage 7 hL (H.densitySum d 7 hL)) ≤ K * ρ ^ 3 :=
  bound 7 hL hB

/-- A product vector with the same factor at every site is fixed by a cyclic shift.
The embedding column may have an arbitrary overall phase. -/
theorem shiftInvariant_of_product (L : ℕ) (hL : L ∈ H.sizes)
    (u : Fin H.dim → ℂ) (product : ∀ i, ∃ c : ℂ, ∀ x, H.J L hL x i = c * ∏ j, u (x j)) :
    H.ShiftInvariant L hL := by
  let : NeZero L := ⟨(H.positive L hL).ne'⟩
  let e := Chain.shiftWord H.dim L
  have fixed (x : Fin L → Fin H.dim) (i : H.Basis L hL) : H.J L hL (e x) i = H.J L hL x i := by
    obtain ⟨c, col⟩ := product i
    rw [col, col]
    exact congrArg (c * ·) (Equiv.prod_comp (Equiv.addRight (1 : Fin L)) (fun j => u (x j)))
  change Commute (Physical.projector (H.J L hL))
    (e.toPEquiv.toMatrix : Op (Fin H.dim) (Fin L))
  rw [commute_iff_eq, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp only [Matrix.submatrix_apply, id_eq, e.symm_apply_apply, Physical.projector,
    Matrix.mul_apply, Matrix.conjTranspose_apply, fixed]

/-- A single product vector at each length leaves only scalar physical operators.
The same argument applies to any one-dimensional physical space. -/
theorem not_of_one_dimensional (unbounded : ∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L)
    (one : ∀ L hL, Fintype.card (H.Basis L hL) = 1) : ¬ Satisfies H := by
  intro h
  refine H.not_positiveVariance_of_scalar unbounded ?_ ?_ (h 1 le_rfl).energy.2
  · intro L hL
    obtain ⟨i, _⟩ := Fintype.card_eq_one_iff.mp (one L hL)
    exact ⟨i⟩
  · intro L hL
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp (one L hL)
    refine ⟨H.hamiltonian L hL i i, ?_⟩
    ext x y
    rw [hi x, hi y, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

end Lean4QIntegrability.QuasilocalHierarchy
