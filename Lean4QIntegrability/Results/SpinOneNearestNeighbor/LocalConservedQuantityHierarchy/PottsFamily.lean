module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.PottsRange
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainSymmetry
import all Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainHierarchy
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas

/-!
# Pairwise commuting Hermitian charges for the self-dual three-state clock chain

Apply the component construction of `Train.of_compatible` to the even
coefficients. Their exact support was determined by a projector at the
last site, without assuming injectivity of the interaction.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
  (splitBond splitBond_generates)

theorem hamiltonian_formula (p : Parameters) (hp : potts p) (N : ℕ) (fit : 2 ≤ N) :
    ∃ x y : ℂ, hamiltonian .periodic p N =
      x • Chain.translationSum .periodic fit (coeff 1 B) + y • (1 : Endo N) := by
  obtain ⟨t, -, hk, hv⟩ := hp
  let a : ℂ := ↑(-t / 2)
  apply of_density p (splitBond_generates p) _ a (a * 2) _ N fit
  rw [Clock.density p hk hv, B1, smul_add, smul_smul]

theorem hierarchy (p : Parameters) (hp : potts p) :
    Satisfies (periodic.family p) := by
  have ham := hamiltonian_formula p hp
  classical
  have two : EventualRangeBound (periodic.family p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  have finite : ∃ t, EventualRangeBound (periodic.family p) t := ⟨2, two⟩
  have least := Nat.find_min' finite two
  refine ⟨Nat.find finite, ⟨Nat.find_spec finite, fun _ hs => Nat.find_min finite hs⟩,
    fun a => a + 2, fun a => 2 * (a + 2), (show Nat.find finite < 3 by omega),
    fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩, fun N hN => ?_⟩
  have size : 2 ≤ N := hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have active (k : ℕ) (room : 2 * (k + 2) ≤ m + 1) :
      ∃ a : ℂ, component (localTerm P m (2 * k)) a ∉ Chain.rangeLE Site .periodic (m + 1) (k + 1) :=
    component_strict _ (exact_range k room).2
  choose phase valid using active
  refine ⟨fun a => component (localTerm P m (2 * a.val)) (phase a.val a.2.2), fun a => ?_, fun a c => ?_⟩
  · have room : 2 * (a.val + 2) ≤ m + 1 := a.2.2
    have bounded : localTerm P m (2 * a.val) ∈ Chain.rangeLE Site .periodic (m + 1) (a.val + 2) :=
      (exact_range a.val room).1
    let z := phase a.val room
    have scaled := Submodule.smul_mem _ z bounded
    refine ⟨Matrix.isHermitian_add_transpose_self _, ⟨?_, ?_⟩, valid a.val room⟩
    · exact Submodule.add_mem _ scaled (adjoint_local scaled)
    · have h : Commute (localTerm P m (2 * a.val)) (hamiltonian .periodic p (m + 1)) := by
        obtain ⟨x, y, e⟩ := ham _ size
        rw [e, ← total_zero B0 (dot_zero P) size]
        exact ((compatibleP.joint (j := 2 * a.val) (k := 0) (m := m) (by omega)
          size).smul_right x).add_right ((Commute.one_right _).smul_right y)
      have adj := commute_adjoints h
      rw [(hamiltonian_isHermitian .periodic p (m + 1)).eq] at adj
      change Commute (hamiltonian .periodic p (m + 1)) (component (localTerm P m (2 * a.val)) z)
      rw [component, Matrix.conjTranspose_smul]
      exact ((h.smul_left z).add_left (adj.smul_left _)).symm
  · have ra : 2 * (a.val + 2) ≤ m + 1 := a.2.2
    have rc : 2 * (c.val + 2) ≤ m + 1 := c.2.2
    exact components compatibleP (by omega) (by omega) _ _

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train.Potts
