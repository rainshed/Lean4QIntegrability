module

public import Lean4QIntegrability.Criteria.LocalConservedQuantityHierarchy.Basic
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperTop
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.SuperPhysical
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# The full periodic hierarchy on the superintegrable chiral clock line
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy (Satisfies EventualRangeBound)
open Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond splitBond_generates)

variable {N : ℕ}

theorem reflect_h {X Y : Endo N} (x : X.IsHermitian) (y : Y.IsHermitian) :
    (reflect X Y).IsHermitian := by
  rw [Matrix.IsHermitian]
  simp only [reflect, Ring.lie_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, x.eq, y.eq]
  noncomm_ring

theorem row_h {X Y : Endo N} (x : X.IsHermitian) (y : Y.IsHermitian) (k : ℕ) :
    (row X Y k).IsHermitian := by
  induction k using Nat.twoStepInduction with
  | zero => exact x
  | one => exact y
  | more n a b => rw [row]; exact reflect_h b a

theorem line_h {X Y : Endo N} (x : X.IsHermitian) (y : Y.IsHermitian) (k : ℤ) :
    (line X Y k).IsHermitian := by
  cases k with
  | ofNat n => exact row_h x y _
  | negSucc n => exact row_h y x _

theorem integral_h {X Y : Endo N} (x : X.IsHermitian) (y : Y.IsHermitian) (l : ℝ) (k : ℕ) :
    (integral X Y (l : ℂ) k).IsHermitian := by
  have a (i : ℤ) := (line_h x y i).eq
  simp only [Matrix.IsHermitian, integral, pair, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, a, Complex.star_def, Complex.conj_ofReal]

theorem total_h {X : Bond} (e : X.IsHermitian) (sz : 2 ≤ N) :
    (total sz X).IsHermitian := by
  simp only [Matrix.IsHermitian, total, Chain.translationSum, Matrix.conjTranspose_sum,
    Op.embed_conjTranspose, e.eq]

theorem hermA (sz : 2 ≤ N) : (A sz).IsHermitian := by
  apply total_h
  rw [pot]
  ext i j
  by_cases u : i = j
  · subst j
    have t (a : Site) : star (weight a) = weight a := by
      fin_cases a <;> norm_num [weight]
    rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, t]
  · simp [u, Ne.symm u]

theorem ham (p : Parameters) {t l : ℝ}
    (hk : p.K = (-t * l) • (clockSymm + (1 / Real.sqrt 3) • clockSkew))
    (hv : p.v = diagonalField (-t) t) (room : 3 ≤ N) :
    hamiltonian .periodic p N =
      (6 * (t : ℂ)) • (A (by omega : 2 ≤ N) + (l : ℂ) • B (by omega : 2 ≤ N)) := by
  have e : total (by omega : 2 ≤ N) (splitBond p) = hamiltonian .periodic p N :=
    (splitBond_generates p).2 N (show 2 ≤ N by omega) (by omega)
  rw [← e, physical p hk hv, scalar_total, plus_total, scalar_total, scalar_total, h,
    plus_total, same_sites room, A, B]
  module

theorem hierarchy (p : Parameters) (hp : superintegrablePotts p) :
    Satisfies (periodic.family p) := by
  classical
  obtain ⟨t, l,-, hl, hk, hv⟩ := hp
  have two : EventualRangeBound (periodic.family p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  have finite : ∃ t, EventualRangeBound (periodic.family p) t := ⟨2, two⟩
  have least := Nat.find_min' finite two
  refine ⟨Nat.find finite, ⟨Nat.find_spec finite, fun _ hs => Nat.find_min finite hs⟩,
    fun a => a + 2, fun a => 2 * (a + 2), (show Nat.find finite < 3 by omega),
    fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩, fun N hN => ?_⟩
  have fit : 2 ≤ N := hN
  refine ⟨fun i => integral (A fit) (B fit) (l : ℂ) i.val, fun i => ?_, fun i j => ?_⟩
  · have r : 2 * (i.val + 2) ≤ N := i.2.2
    have sz : 4 ≤ N := by omega
    have nn : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have bounds := precise sz l nn i.val i.2.1 r
    refine ⟨integral_h (hermA fit) (total_h hermK fit) l i.val, ⟨bounds.1, ?_⟩, bounds.2⟩
    change Commute (hamiltonian .periodic p N) _
    rw [ham p hk hv (by omega)]
    apply Commute.smul_left
    exact commute_iff_lie_eq.mpr (conserved (dg_first (by omega : 3 ≤ N)) (dg_second sz) l i.val)
  · have r : 2 * (i.val + 2) ≤ N := i.2.2
    exact commute_iff_lie_eq.mpr
      (joint (dg_first (by omega)) (dg_second (by omega : 4 ≤ N)) l i.val j.val)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager.Super
