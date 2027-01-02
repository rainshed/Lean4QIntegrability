module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsPassive
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsEnd

/-!
# Propagation by one site every two orders
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

abbrev RowFamily := (m : ℕ) → Series (m + 2)
def Evolves (Y : RowFamily) :=
  ∀ m, Y (m + 1) = gate (m + 1) * PowerSeries.map (tail (m + 2)) (Y m) *
    PowerSeries.map (front (m + 1)) (invOfUnit B 1)

theorem evolves : Evolves W := fun m => by rw [W, transport]; rfl

def marked : RowFamily := fun m => C (last m) * W m - W m * C (last m)

theorem marked_coeff (m j : ℕ) : coeff j (marked m) = ⁅last m, coeff j (W m)⁆ := by
  rw [marked, map_sub, coeff_C_mul, coeff_mul_C, Ring.lie_def]

theorem marked_evolves : Evolves marked := by
  intro m
  have h (A : Series 2) : Commute (C (last (m + 1))) (PowerSeries.map (front (m + 1)) A) := by
    apply commutes_C.mpr
    intro i
    rw [coeff_map]
    exact last_comm _ _
  rw [marked, marked, evolves m, map_sub, map_mul, map_mul, map_C, ← last_tail,
    mul_sub, sub_mul]
  unfold gate
  simp only [mul_assoc, (h B).left_comm, (h (invOfUnit B 1)).symm.eq]

variable {Y : RowFamily} (e : Evolves Y) {m : ℕ}
include e

theorem Evolves.expansion (j : ℕ) : coeff j (Y (m + 1)) =
    ∑ p ∈ Finset.antidiagonal j, coeff p.1 (action (coeff p.2 (Y m))) := by
  rw [e m, sandwich_coeff]
  simp only [coeff_map, action]

theorem Evolves.passive_at (j : ℕ)
    (prior : ∀ i, i + 2 ≤ j → Passive (coeff i (Y m))) :
    Passive (coeff j (Y (m + 1))) := by
  rw [e.expansion]
  apply passive_sum
  rintro ⟨i, t⟩ h
  have u : i + t = j := Finset.mem_antidiagonal.mp h
  change Passive (coeff i (action (coeff t (Y m))))
  rcases i with _|_|i
  · rw [action_zero]; exact passive_tail _
  · exact first_passive _
  · exact action_passive (prior t (by omega)) _

theorem Evolves.stable_at (j : ℕ)
    (prior : ∀ i, i < j → Short (coeff i (Y m))) :
    coeff j (Y (m + 1)) = tail (m + 2) (coeff j (Y m)) := by
  rw [e.expansion, Finset.sum_eq_single (0, j)]
  · exact action_zero _
  · rintro ⟨i, t⟩ h ne
    have u : i + t = j := Finset.mem_antidiagonal.mp h
    cases i with
    | zero => exact (ne (Prod.ext rfl (show t = j by omega))).elim
    | succ i => exact action_short _ (prior t (by omega)) i
  · simp

theorem Evolves.boundary (j : ℕ)
    (prior : ∀ i, i < j → Short (coeff i (Y m))) :
    coeff (j + 1) (Y (m + 1)) =
      tail (m + 2) (coeff (j + 1) (Y m)) + coeff 1 (action (coeff j (Y m))) := by
  rw [e.expansion, Finset.Nat.sum_antidiagonal_succ, action_zero, Finset.sum_eq_single (0, j)]
  · rintro ⟨i, t⟩ h ne
    have u : i + t = j := Finset.mem_antidiagonal.mp h
    have q : t ≠ j := fun z => ne (Prod.ext (show i = 0 by omega) z)
    exact action_short _ (prior t (by omega)) i
  · simp

theorem Evolves.second (j : ℕ)
    (prior : ∀ i, i < j → Short (coeff i (Y m))) :
    coeff (j + 2) (Y (m + 1)) = tail (m + 2) (coeff (j + 2) (Y m)) +
    (coeff 1 (action (coeff (j + 1) (Y m))) + coeff 2 (action (coeff j (Y m)))) := by
  rw [e.expansion, Finset.Nat.sum_antidiagonal_succ, action_zero,
    Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, j)]
  · rintro ⟨i, t⟩ h ne
    have u : i + t = j := Finset.mem_antidiagonal.mp h
    have q : t ≠ j := fun z => ne (Prod.ext (show i = 0 by omega) z)
    exact action_short _ (prior t (by omega)) (i + 1)
  · simp

theorem Evolves.extend (j : ℕ)
    (prior : ∀ i, i < j → Short (coeff i (Y m)))
    (pass : Passive (coeff j (Y m))) :
    ∀ i, i < j + 2 → Short (coeff i (Y (m + 1))) := by
  intro i hi
  by_cases eq : i = j + 1
  · subst i
    rw [e.boundary j prior, action_first_tail pass]
    exact short_add ⟨_, rfl⟩ ⟨_, rfl⟩
  exact ⟨_, e.stable_at i (fun t ht => prior t (by omega))⟩

omit e in
theorem upper (m : ℕ) :
    (∀ j, j < 2 * m + 1 → Short (coeff j (W (m + 1)))) ∧ Passive (coeff (2 * m + 1) (W (m + 1))) := by
  induction m with
  | zero =>
    refine ⟨fun j hj => ⟨_, evolves.stable_at j (fun i hi => by omega)⟩,
      evolves.passive_at _ (fun i hi => by omega)⟩
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega]
    refine ⟨evolves.extend _ ih.1 ih.2, evolves.passive_at _ ?_⟩
    intro i hi
    by_cases h : i = 2 * m + 1
    · subst i; exact ih.2
    exact (ih.1 _ (by omega)).passive

omit e in
theorem lower (m : ℕ) :
    (∀ j, j < 2 * m → Short (coeff j (marked m))) ∧
    (∀ i, i ≤ 2 * m + 1 → Passive (coeff i (marked m))) := by
  induction m with
  | zero =>
    refine ⟨fun j hj => by omega, fun i hi => ?_⟩
    rw [marked_coeff]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [W0]; exact marked_start
    · rw [marked_one]
      exact Short.passive ⟨0, (map_zero _).symm⟩
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    exact ⟨marked_evolves.extend _ ih.1 (ih.2 _ (by omega)),
      fun j hj => marked_evolves.passive_at _ (fun i hi => ih.2 i (by omega))⟩

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
