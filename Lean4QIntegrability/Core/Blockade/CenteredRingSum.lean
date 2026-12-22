module

public import Lean4QIntegrability.Core.Blockade.RingCharges
public import Lean4QIntegrability.Core.Quasilocal.UniformVariance

/-! # Fixed local densities modulo scalar shifts -/

@[expose] public section

namespace Lean4QIntegrability.BlockadeFamily
noncomputable section

open Blockade Physical Filter Topology

variable {H : BlockadeFamily .periodic} {X : H.toPhysical.OperatorFamily} {m : ℕ}

/-- A single fixed density represents all sufficiently long rings up to
scalar shifts. The shift may depend arbitrarily on the length. -/
def CenteredRingSum (H : BlockadeFamily .periodic) (A : H.toPhysical.OperatorFamily) : Prop :=
  ∃ X, H.EventuallyRingSum X ∧ ∀ᶠ L in H.toPhysical.lengthFilter,
    centered (A L.val L.property) = centered (X L.val L.property)

theorem EventuallyRingSum.centeredRingSum (h : H.EventuallyRingSum X) :
    H.CenteredRingSum X := ⟨X, h, .of_forall fun _ => rfl⟩

private def centerMap {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := centered
  map_add' := Physical.centered_add
  map_smul' := fun z A => centered_smul z A

theorem CenteredRingSum.of_shift {k : ℕ} (D : Op (Fin 2) (Fin k))
    (rep : ∀ᶠ L in H.toPhysical.lengthFilter, ∃ h : k ≤ L.val, ∃ c : ℂ,
      (X L.val L.property : Phys .periodic L.val) - ringSum h D = c • 1) : H.CenteredRingSum X := by
  let Y : H.toPhysical.OperatorFamily :=
    fun L _ => if h : k ≤ L then ringSum h D else 0
  refine ⟨Y, ⟨k, D, ?_⟩, ?_⟩
  · filter_upwards [rep] with L h
    exact ⟨h.choose, dite_eq_left h.choose⟩
  filter_upwards [rep] with L h
  obtain ⟨fit, c, eq⟩ := h
  have ne : Nonempty (Basis .periodic L.val) :=
    ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
  have e : Y L.val L.property = ringSum fit D := dite_eq_left fit
  rw [e]
  have hc := congrArg centerMap eq
  have sub := map_sub (centerMap (ι := Basis .periodic L.val))
    (X L.val L.property) (ringSum fit D)
  exact sub_eq_zero.mp (sub.symm.trans (hc.trans (centered_scalar (ι := Basis .periodic L.val) c)))

theorem CenteredRingSum.realCombination {Q : Fin m → H.toPhysical.OperatorFamily}
    (fixed : ∀ a, H.CenteredRingSum (Q a)) (v : Fin m → ℝ) :
    H.CenteredRingSum (H.toPhysical.realCombination Q v) := by
  unfold CenteredRingSum at fixed
  choose Y rep eq using fixed
  refine ⟨_, EventuallyRingSum.realCombination rep v, ?_⟩
  filter_upwards [eventually_all.mpr eq] with L e
  change centerMap (∑ a, (v a : ℂ) • Q a L.val L.property) =
    centerMap (∑ a, (v a : ℂ) • Y a L.val L.property)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul]
  exact congrArg ((v a : ℂ) • ·) (e a)

theorem CenteredRingSum.ql (h : H.CenteredRingSum X) : H.toPhysical.QL X := by
  obtain ⟨Y, rep, eq⟩ := h
  obtain ⟨B, K, ρ, d, hk, hr, lt, conv, inv, bound, tail⟩ := rep.ql
  obtain ⟨C, same⟩ := (H.toPhysical.eventually_length_iff _).mp eq
  have hc (L) (hL : L ∈ H.sizes) (large : max B C ≤ L) :
      H.toPhysical.centeredPerSite X L hL = H.toPhysical.centeredPerSite Y L hL :=
    congrArg ((L : ℂ)⁻¹ • ·) (same L hL (max_le_iff.mp large).2)
  refine ⟨max B C, K, ρ, d, hk, hr, lt, conv, ?_, ?_, ?_⟩
  · intro L hL large
    rw [hc L hL large]
    exact inv L hL (max_le_iff.mp large).1
  · exact fun L hL large => bound L hL (max_le_iff.mp large).1
  · intro L hL large
    rw [hc L hL large]
    exact tail L hL (max_le_iff.mp large).1

/-- Non-scalarity on an unbounded subsequence suffices. Positive
variance still holds along the entire family of allowed lengths. -/
theorem CenteredRingSum.positiveVariance
    (h : H.CenteredRingSum X) (herm : ∀ L hL, (X L hL).IsHermitian)
    (nonScalar : ∃ᶠ L in H.toPhysical.lengthFilter, ∀ z : ℂ,
      X L.val L.property ≠ z • 1) :
    H.toPhysical.PositiveVariance X := by
  obtain ⟨Y, ⟨k, D, rep⟩, same⟩ := h
  obtain ⟨c, _, limit, test⟩ := exists_ringVariance D
  have grow : Tendsto (fun L : H.toPhysical.sizes => L.val)
      H.toPhysical.lengthFilter atTop := tendsto_comap
  refine ⟨c, ?_, ?_⟩
  · have large := grow.eventually (eventually_ge_atTop (2 * k + 1))
    obtain ⟨L, ne, eq, ⟨_, hy⟩, hL⟩ :=
      (nonScalar.and_eventually (same.and (rep.and large))).exists
    refine (test _ hL).mpr ?_
    rintro ⟨z, hz⟩
    have : Nonempty (Basis .periodic L.val) :=
      ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
    rw [hy, hz] at eq
    have zero := centered_scalar (ι := Basis .periodic L.val) z
    exact ne _ (sub_eq_zero.mp (eq.trans zero))
  · refine (limit.comp grow).congr' ?_
    filter_upwards [same, rep] with L eq hy
    obtain ⟨fit, val⟩ := hy
    rw [H.toPhysical.variancePerSite_eq_hsSquared X L (herm _ _), eq, val]
    exact dite_eq_left fit

end
end Lean4QIntegrability.BlockadeFamily
