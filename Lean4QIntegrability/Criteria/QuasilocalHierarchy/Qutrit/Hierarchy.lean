module

public import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Qutrit.Density
public import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Examples

@[expose] public section

open Filter Topology

namespace Lean4QIntegrability.QuasilocalHierarchy.Qutrit
noncomputable section

variable {n L : ℕ}

def group (n : ℕ) (a : Fin (n + 1)) : chain.OperatorFamily := charge a.val

private def values (v : Fin (n + 1) → ℝ) (x : Word L) : ℂ :=
  ∑ a, (v a : ℂ) * total L a.val x

private theorem realCombination (v : Fin (n + 1) → ℝ) (hL : L ∈ chain.sizes) :
    chain.realCombination (group n) v L hL = Matrix.diagonal (values (L := L) v) := by
  change (∑ a, (v a : ℂ) • Matrix.diagonal (total L a.val)) =
    Matrix.diagonal (values (L := L) v)
  ext x y
  rw [Matrix.sum_apply]
  by_cases h : x = y
  · subst y
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, values]
  · simp [Matrix.diagonal_apply_ne _ h]

private theorem mean_values (v : Fin (n + 1) → ℝ) (hL : 2 * (n + 2) ≤ L) :
    mean (values (L := L) v) = 0 := by
  unfold values
  rw [mean_sum (fun a x => (v a : ℂ) * total L a.val x)]
  apply Finset.sum_eq_zero
  intro a _
  rw [mean_smul, mean_total _ (by omega), mul_zero]

private theorem mean_values_sq (v : Fin (n + 1) → ℝ) (hL : 2 * (n + 2) ≤ L) :
    mean (fun x : Word L => values v x * values v x) =
      (L : ℂ) * (4 / 9) * (∑ a, (v a : ℂ) ^ 2) := by
  let f (a : Fin (n + 1)) (x : Word L) := (v a : ℂ) * total L a.val x
  have inner (a b : Fin (n + 1)) :
      mean (fun x => f a x * f b x) =
        if a = b then (L : ℂ) * (4 / 9) * (v a : ℂ) ^ 2 else 0 := by
    have prod : (fun x => f a x * f b x) = fun x : Word L =>
        ((v a : ℂ) * v b) * (total L a.val x * total L b.val x) := by
      funext x
      exact mul_mul_mul_comm _ _ _ _
    rw [prod, mean_smul, mean_total_mul hL a b]
    by_cases h : a = b
    · subst b
      rw [ite_eq_left rfl, ite_eq_left rfl, pow_two, mul_comm]
    · simp [h]
  change mean (fun x => (∑ a, f a x) * (∑ b, f b x)) = _
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [mean_sum (fun a x => ∑ b, f a x * f b x)]
  have row (a : Fin (n + 1)) := mean_sum (fun b x => f a x * f b x)
  simp_rw [row, inner]
  simp

/-- At all lengths beyond the stated threshold, the variance form per site is
already exactly four ninths times the sum of squares. -/
theorem variance (v : Fin (n + 1) → ℝ) (hL : L ∈ chain.sizes) (large : 2 * (n + 2) ≤ L) :
    chain.variancePerSite (chain.realCombination (group n) v) ⟨L, hL⟩ =
      (4 / 9) * ∑ a, v a ^ 2 := by
  change (Physical.normalizedTrace
    (Physical.centered (chain.realCombination (group n) v L hL) ^ 2)).re / (L : ℝ) = _
  rw [realCombination]
  have eval : Physical.normalizedTrace
      (Physical.centered (Matrix.diagonal (values (L := L) v)) ^ 2) =
        (L : ℂ) * (4 / 9) * ∑ a, (v a : ℂ) ^ 2 := by
    rw [centered_diagonal (mean_values v large), pow_two, Matrix.diagonal_mul_diagonal,
      trace_diagonal, mean_values_sq v large]
  refine (congrArg (fun y : ℂ => y.re / (L : ℝ)) eval).trans ?_
  have pos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L from hL)
  norm_num [Complex.mul_re, pow_two]
  field_simp

theorem independent (n : ℕ) : chain.Independent (group n) := by
  intro v hv
  have pos : 0 < ∑ a, v a ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => sq_nonneg (v i)) ⟨a, Finset.mem_univ _, sq_pos_of_ne_zero ha⟩
  refine ⟨(4 / 9) * ∑ a, v a ^ 2, mul_pos (by norm_num) pos, ?_⟩
  apply tendsto_const_nhds.congr'
  rw [Filter.EventuallyEq, chain.eventually_length_iff]
  exact ⟨2 * (n + 2), fun _ hL large => (variance v hL large).symm⟩

/-- A concrete hierarchy on unconstrained three-state rings with the identity embedding. -/
theorem hierarchy : periodic.applicable chain ∧ periodic.property chain := by
  refine ⟨(applicable_toPhysical_iff ordinary).mpr ?_, ?_⟩
  · exact ⟨fun M => ⟨M + 1, Nat.zero_lt_succ _, Nat.le_succ _⟩, hermitian 0, by decide⟩
  · intro n _
    exact ⟨group n, 2 * (n + 2), fun a => hermitian a.val, rfl,
      fun a => quasilocal a.val (1 / 2) (by norm_num) (by norm_num),
      fun L hL _ a b => commute a.val b.val L hL, independent n⟩

end
end Lean4QIntegrability.QuasilocalHierarchy.Qutrit
