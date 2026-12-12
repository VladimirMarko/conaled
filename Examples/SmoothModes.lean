import Examples.SmoothGeometricSite
import SquareKit.Internal.Cubical.SmoothModes

/-! A proper covering sieve contains every point. At the zero algebra
the point product is terminal while raw constant Booleans fail descent. -/
noncomputable section
set_option autoImplicit false
namespace Examples.SmoothModes
open CategoryTheory Limits Opposite SquareKit SquareKit.Cubical SquareKit.Cubical.SmoothModes
open SmoothPresentationSite SmoothGeometricSite

theorem proper_sieve_contains_points : principalSieve line lineOpens ≠ ⊤ ∧
    ∀ p : point ⟶ op line, principalSieve line lineOpens p :=
  ⟨line_cover_proper, point_mem _ (SmoothOpenSite.finite_topology_le _ line_cover)⟩

def zeroStageProduct (K : Cubical.Presheaf.Context) :
    IsTerminal ((pointMode.directImage.obj K).obj (op (op zeroStage))) :=
  emptyProduct _ (SmoothOpenSite.finite_topology_le _ empty_cover) K

theorem constant_bool_not_sheaf : ¬ CategoryTheory.Presheaf.IsSheaf SmoothOpenSite.topology
    (constantMode.inverseImage.obj ((Functor.const Cubeᵒᵖ).obj Bool)) := by
  intro h
  have t := terminalOfConstantSheaf _ (SmoothOpenSite.finite_topology_le _ empty_cover) _ h
  have e := t.hom_ext ((Functor.const Cubeᵒᵖ).map (↾fun _ : Bool => true)) (𝟙 _)
  have bad := congrArg (fun f => f.app (op (⟨0⟩ : Cube)) false) e
  exact Bool.noConfusion bad

end Examples.SmoothModes
