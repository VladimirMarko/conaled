import Examples.LatticeTransport
import Examples.GeometricMatroids

/-! Direct ordered-pair transport from the Boolean lattice to geometric flats. -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.LatticeTransportBridge
open SquareKit.StructureIdentity Examples.CompositionalStructureIdentity

/-- The existing geometric-lattice representation supplies a distinct target carrier. -/
noncomputable def flatsBridge := Examples.GeometricMatroids.booleanFlats

def inclusion : OrderedPair (Set (Fin 2)) := ⟨(∅, {0}), Set.empty_subset _⟩

noncomputable def flatInclusion := directTransport flatsBridge inclusion

theorem flats_transport :
    lattice.transport flatsBridge.toEquiv (latticeModel (Set (Fin 2))) =
      latticeModel (Applications.Matroid.Flat (Applications.Matroid.Geometric.matroid (Set (Fin 2)))) :=
  orderIso_transport flatsBridge

theorem flatInclusion_strict : flatInclusion.val.1 ≠ flatInclusion.val.2 := by
  intro h
  have h' := flatsBridge.injective h
  change (∅ : Set (Fin 2)) = {0} at h'
  have : (0 : Fin 2) ∈ (∅ : Set (Fin 2)) := h'.symm ▸ Set.mem_singleton 0
  exact this

end Examples.LatticeTransportBridge
