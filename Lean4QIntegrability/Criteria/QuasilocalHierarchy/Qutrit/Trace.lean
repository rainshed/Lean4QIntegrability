module

public import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Basic
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lean4QIntegrability.QuasilocalHierarchy.Qutrit
noncomputable section

abbrev Word (L : ℕ) := Fin L → Fin 3

def z : Fin 3 → ℂ := ![-1, 0, 1]

variable {L : ℕ}

def pair (i j : Fin L) (x : Word L) : ℂ := z (x i) * z (x j)

def total (L a : ℕ) (x : Word L) : ℂ :=
  ∑ i : Fin L, pair i (Chain.offset i (a + 1)) x

theorem z_real (s : Fin 3) : star (z s) = z s := by
  fin_cases s <;> simp [z]

theorem pair_real (i j : Fin L) (x : Word L) : star (pair i j x) = pair i j x := by
  simp only [pair, star_mul, z_real, mul_comm]

theorem total_real (a : ℕ) (x : Word L) : star (total L a x) = total L a x := by
  simp only [total, star_sum, pair_real]

/-- The normalized trace of a diagonal operator. -/
def mean (f : Word L → ℂ) : ℂ := (∑ x, f x) / Fintype.card (Word L)

theorem mean_sum {ι : Type} [Fintype ι] (f : ι → Word L → ℂ) :
    mean (fun x => ∑ i, f i x) = ∑ i, mean (f i) := by
  simp only [mean, div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem mean_smul (c : ℂ) (f : Word L → ℂ) :
    mean (fun x => c * f x) = c * mean f := by
  rw [mean, mean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_product (f : Fin L → Fin 3 → ℂ) :
    mean (fun x => ∏ i, f i (x i)) = ∏ i, (∑ s, f i s) / 3 := by
  rw [mean, ← Fintype.prod_sum f, Finset.prod_div_distrib]
  simp [Word]

private def site (i t : Fin L) (s : Fin 3) : ℂ := if t = i then z s else 1

private def localPair (i j t : Fin L) (s : Fin 3) : ℂ := site i t s * site j t s

private theorem product_pair (i j : Fin L) (x : Word L) :
    ∏ t, localPair i j t (x t) = pair i j x := by
  simp only [localPair, Finset.prod_mul_distrib]
  simp [site, pair]

private theorem mean_pair (i j : Fin L) (hij : i ≠ j) : mean (pair i j) = 0 := by
  have eq := mean_product (localPair i j)
  simp only [product_pair] at eq
  rw [eq]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  norm_num [localPair, site, hij, z, Fin.sum_univ_three]

theorem mean_pair_sq (i j : Fin L) (hij : i ≠ j) :
    mean (fun x => pair i j x * pair i j x) = 4 / 9 := by
  let f (t : Fin L) (s : Fin 3) := localPair i j t s * localPair i j t s
  have eq := mean_product f
  have localMean (t : Fin L) : (∑ s, f t s) / 3 =
      (if t = i then (2 / 3 : ℂ) else 1) * (if t = j then (2 / 3 : ℂ) else 1) := by
    by_cases hi : t = i
    · subst t
      norm_num [f, localPair, site, hij, z, Fin.sum_univ_three]
    · by_cases hj : t = j
      · subst t
        norm_num [f, localPair, site, hi, z, Fin.sum_univ_three]
      · norm_num [f, localPair, site, hi, hj, z, Fin.sum_univ_three]
  simp only [localMean, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    at eq
  unfold f at eq
  simp only [Finset.prod_mul_distrib, product_pair] at eq
  rw [eq]
  norm_num

private theorem unmatched (i j k l : Fin L) (hij : i ≠ j) (first : i ≠ k) (last : i ≠ l) :
    mean (fun x => pair i j x * pair k l x) = 0 := by
  have eq := mean_product (fun t s => localPair i j t s * localPair k l t s)
  simp only [Finset.prod_mul_distrib, product_pair] at eq
  rw [eq]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  norm_num [localPair, site, hij, first, last, z, Fin.sum_univ_three]

private theorem mean_distinct (i j k l : Fin L) (hij : i ≠ j)
    (forward : ¬ (i = k ∧ j = l)) (reverse : ¬ (i = l ∧ j = k)) :
    mean (fun x => pair i j x * pair k l x) = 0 := by
  by_cases hi : i = k ∨ i = l
  · have hji : j ≠ k ∧ j ≠ l := by
      rcases hi with rfl | rfl
      · exact ⟨hij.symm, fun eq => forward ⟨rfl, eq⟩⟩
      · exact ⟨fun eq => reverse ⟨rfl, eq⟩, hij.symm⟩
    have swap : pair i j = pair j i := funext fun _ => mul_comm _ _
    rw [swap]
    exact unmatched j i k l hij.symm hji.1 hji.2
  · exact unmatched i j k l hij (fun h => hi (.inl h)) (fun h => hi (.inr h))

private theorem offset_injective (i : Fin L) {a b : ℕ} (ha : a < L) (hb : b < L)
    (e : Chain.offset i a = Chain.offset i b) : a = b :=
  congrArg Fin.val ((Chain.shift i le_rfl).injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) e)

theorem offset_ne (i : Fin L) (a : ℕ) (ha : a + 1 < L) : i ≠ Chain.offset i (a + 1) := by
  intro e
  have zero : Chain.offset i 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  have := offset_injective i i.pos ha (zero.trans e)
  omega

theorem offset_add (i : Fin L) (a b : ℕ) :
    Chain.offset (Chain.offset i a) b = Chain.offset i (a + b) := by
  apply Fin.ext
  simp [Nat.mod_add_mod, Nat.add_assoc]

theorem mean_total (a : ℕ) (ha : a + 1 < L) : mean (total L a) = 0 := by
  rw [show total L a = fun x => ∑ i : Fin L, pair i (Chain.offset i (a + 1)) x from rfl,
    mean_sum (fun i => pair i (Chain.offset i (a + 1)))]
  exact Finset.sum_eq_zero fun i _ => mean_pair _ _ (offset_ne i a ha)

theorem mean_total_mul {n : ℕ} (hL : 2 * (n + 2) ≤ L) (a b : Fin (n + 1)) :
    mean (fun x => total L a.val x * total L b.val x) =
      if a = b then (L : ℂ) * (4 / 9) else 0 := by
  let p (a : Fin (n + 1)) (i : Fin L) := pair i (Chain.offset i (a.val + 1))
  have inner (i j : Fin L) : mean (fun x => p a i x * p b j x) =
      if a = b ∧ i = j then 4 / 9 else 0 := by
    have ha : a.val + 1 < L := by omega
    have hb : b.val + 1 < L := by omega
    split
    next h =>
      obtain ⟨rfl, rfl⟩ := h
      exact mean_pair_sq _ _ (offset_ne i a.val ha)
    next h =>
      apply mean_distinct _ _ _ _ (offset_ne i a.val ha)
      · rintro ⟨rfl, eq⟩
        exact h ⟨Fin.ext (Nat.succ.inj (offset_injective i ha hb eq)), rfl⟩
      · rintro ⟨eq, rfl⟩
        rw [offset_add] at eq
        exact offset_ne i (a.val + b.val + 1) (by omega) (by convert eq using 2; omega)
  change mean (fun x => (∑ i, p a i x) * (∑ j, p b j x)) = _
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [mean_sum (fun i x => ∑ j, p a i x * p b j x)]
  have term (i : Fin L) := mean_sum (fun j x => p a i x * p b j x)
  simp_rw [term, inner]
  by_cases h : a = b <;> simp [h]

end
end Lean4QIntegrability.QuasilocalHierarchy.Qutrit
