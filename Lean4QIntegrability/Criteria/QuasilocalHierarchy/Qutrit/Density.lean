module

public import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Qutrit.Operators

@[expose] public section

namespace Lean4QIntegrability.QuasilocalHierarchy.Qutrit
noncomputable section

variable {L : ℕ}

private theorem embed_diagonal {m : ℕ} (e : Fin m ↪ Fin L) (f : Word m → ℂ) :
    Op.embed e (Matrix.diagonal f) = Matrix.diagonal (fun x => f (x ∘ e)) := by
  ext x y
  rw [Op.embed_apply]
  by_cases h : x = y
  · subst y
    simp
  rw [Matrix.diagonal_apply_ne _ h]
  split
  next outside =>
    apply Matrix.diagonal_apply_ne
    intro inside
    apply h
    funext i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      exact congrFun inside j
    · exact outside i (fun j eq => hi ⟨j, eq⟩)
  next => rfl

/-- Only the central and rightmost sites of the interval carry a factor `Z`. -/
def layer (r : ℕ) : Op (Fin 3) (Fin (2 * r + 1)) :=
  Matrix.diagonal (pair ⟨r, by omega⟩ ⟨2 * r, by omega⟩)

def densities (a : ℕ) : chain.DensityFamily :=
  fun r _ _ => if r = a + 1 then layer r else 0

theorem embedded_layer (hL : L ∈ chain.sizes) (r : ℕ) (hr : r < L / 2) :
    let i : Fin L := ⟨0, hL⟩
    chain.embedDensity L hL r hr (layer r) = Matrix.diagonal (pair i (Chain.offset i r)) := by
  intro i
  let start := Chain.offset i (L - r)
  let e := Chain.shift start (by omega : 2 * r + 1 ≤ L)
  refine (ordinary.toPhysical_compress L hL (Op.embed e (layer r))).trans ?_
  have center : Chain.offset start r = i := by
    unfold start
    rw [offset_add, Nat.sub_add_cancel (by omega)]
    exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  have right : Chain.offset start (2 * r) = Chain.offset i r := by
    rw [two_mul, ← offset_add, center]
  change Op.embed (B := Fin 3) e (layer r) = Matrix.diagonal (pair i (Chain.offset i r))
  rw [layer, embed_diagonal]
  congr 1
  funext x
  change z (x (Chain.offset start r)) * z (x (Chain.offset start (2 * r))) = _
  rw [center, right]
  rfl

private theorem active (a : ℕ) (hL : L ∈ chain.sizes) (hr : a + 1 < L / 2) :
    let i : Fin L := ⟨0, hL⟩
    chain.embedDensity L hL (a + 1) hr (densities a (a + 1) L hL) =
      Matrix.diagonal (pair i (Chain.offset i (a + 1))) := by
  have eq : densities a (a + 1) L hL = layer (a + 1) := by
    change (if a + 1 = a + 1 then layer (a + 1) else 0 : Op (Fin 3) _) = _
    rw [ite_eq_left rfl]
  rw [eq]
  exact embedded_layer hL (a + 1) hr

theorem single_layer (a : ℕ) (hL : L ∈ chain.sizes) (large : 2 * (a + 2) ≤ L) :
    let i : Fin L := ⟨0, hL⟩
    chain.densitySum (densities a) L hL =
      Matrix.diagonal (pair i (Chain.offset i (a + 1))) := by
  intro i
  let r : Fin (L / 2) := ⟨a + 1, by omega⟩
  unfold PhysicalChainFamily.densitySum
  rw [Finset.sum_eq_single r]
  · exact active a hL r.isLt
  · intro j _ ne
    have miss : j.val ≠ a + 1 := fun eq => ne (Fin.ext eq)
    simp [densities, miss, PhysicalChainFamily.embedDensity]
  · simp

private theorem hs_pair (i j : Fin L) (hij : i ≠ j) :
    Physical.hsSquared (Matrix.diagonal (pair i j)) = 4 / 9 := by
  rw [Physical.hsSquared, (diagonal_hermitian _ (pair_real i j)).eq,
    Matrix.diagonal_mul_diagonal, trace_diagonal, mean_pair_sq i j hij]
  norm_num

/-- Any decay factor between zero and one works. The single nonzero layer
saturates the squared norm bound at its own radius. -/
theorem quasilocal (a : ℕ) (ρ : ℝ) (positive : 0 < ρ) (decay : ρ < 1) :
    chain.QL (charge a) := by
  let K : ℝ := (4 / 9) / ρ ^ (a + 1)
  have pos : 0 < K := div_pos (by norm_num) (pow_pos positive _)
  refine ⟨2 * (a + 2), K, ρ, densities a, pos, positive, decay, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨if r = a + 1 then layer r else 0, fun _ _ => tendsto_const_nhds⟩
  · exact fun _ hL large => average_fixed a hL (by omega)
  · intro L hL large r hr
    by_cases h : r = a + 1
    · subst r
      have value : Physical.hsSquared
          (chain.embedDensity L hL (a + 1) hr (densities a (a + 1) L hL)) = 4 / 9 :=
        (congrArg Physical.hsSquared (active a hL hr)).trans
          (hs_pair _ _ (offset_ne _ a (by omega)))
      rw [value]
      exact le_of_eq (div_mul_cancel₀ _ (pow_ne_zero (a + 1) positive.ne')).symm
    · simpa [densities, h, PhysicalChainFamily.embedDensity, Physical.hsSquared,
        Physical.normalizedTrace] using mul_nonneg pos.le (pow_nonneg positive.le r)
  · intro L hL large
    have value : chain.translationAverage L hL (chain.densitySum (densities a) L hL) =
        chain.centeredPerSite (charge a) L hL :=
      (congrArg (chain.translationAverage L hL) (single_layer a hL large)).trans
        (average_pair a hL (by omega))
    rw [value, sub_self]
    simpa [Physical.hsSquared, Physical.normalizedTrace] using
      mul_nonneg pos.le (pow_nonneg positive.le (L / 2))

end
end Lean4QIntegrability.QuasilocalHierarchy.Qutrit
