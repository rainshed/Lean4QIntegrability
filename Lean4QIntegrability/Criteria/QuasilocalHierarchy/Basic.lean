module

public import Lean4QIntegrability.Core.Catalog.Basic
public import Lean4QIntegrability.Core.Quasilocal.Charges

@[expose] public section

namespace Lean4QIntegrability.QuasilocalHierarchy

/-- The underlying computational word. A full subtype may name the same basis as
the plain function type. -/
def basisWord {d L : ℕ} : (labels : Physical.Labels d L) → Physical.Basis labels → Fin L → Fin d
  | .full => id
  | .selected _ _ => Subtype.val

variable (H : PhysicalChainFamily .periodic)

/-- At a length with full physical image, the columns must be the corresponding
computational basis vectors. This test applies independently at each length. -/
def IdentityOnFull (L : ℕ) (hL : L ∈ H.sizes) : Prop :=
  Physical.projector (H.J L hL) = 1 →
    H.J L hL = (1 : Op (Fin H.dim) (Fin L)).submatrix id (basisWord (H.labels L hL))

def Applicable : Prop :=
  (∀ M : ℕ, ∃ L ∈ H.sizes, M ≤ L) ∧
  (∀ L (hL : L ∈ H.sizes), (H.hamiltonian L hL).IsHermitian) ∧
  2 ≤ H.dim ∧
  ∀ L (hL : L ∈ H.sizes), Nonempty (H.Basis L hL) ∧
    H.ShiftInvariant L hL ∧ IdentityOnFull H L hL

/-- Every count may use a fresh group, its own densities and its own thresholds. -/
def Satisfies : Prop :=
  ∀ n : ℕ, 1 ≤ n → H.Charges n

def periodic : Criterion (PhysicalChainFamily .periodic) where
  applicable := Applicable
  property := Satisfies

end Lean4QIntegrability.QuasilocalHierarchy
