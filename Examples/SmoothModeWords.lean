import SquareKit.Internal.Cubical.SmoothModePull
import SquareKit.Internal.Cubical.SmoothReflectProducts
import SquareKit.Internal.Cubical.SmoothFlat
import Examples.SmoothIndexedTree

/-! Two nonidentity substitutions through the mixed to native to mixed word. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothModeWords
open CategoryTheory Limits SquareKit.Cubical SmoothModes Mode SmoothIndexedTree

abbrev roundTrip : Quiver.Path mixed mixed :=
  (Quiver.Path.nil.cons Generator.constant).cons Generator.point

example : (action.{0} roundTrip).inverseImage = Flat.raw := rfl

abbrev family : Over ((action roundTrip).inverseImage.obj flags) := Over.mk (𝟙 flags)

def operations : Admitted family := LocalOperations.identity flags

theorem changed : IsPullback collapse family.hom family.hom
    ((action roundTrip).inverseImage.map collapse) := collapse_square

theorem nonidentity : collapse ≠ 𝟙 flags := by
  intro e
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e
    Points.here) (Opposite.op (⟨0⟩ : Cube))) true
  exact Bool.false_ne_true h

def flipFlags : flags ⟶ flags :=
  (Functor.const SquareKit.SmoothPresentationSite.Siteᵒᵖ).map
    ((Functor.const Cubeᵒᵖ).map (↾Bool.not))

theorem flipped : IsPullback flipFlags family.hom family.hom
    ((action roundTrip).inverseImage.map flipFlags) :=
  show IsPullback flipFlags (𝟙 flags) (𝟙 flags) flipFlags from IsPullback.of_vert_isIso ⟨by simp⟩

theorem order_matters : collapse ≫ flipFlags ≠ flipFlags ≫ collapse := by
  intro e
  exact Bool.false_ne_true (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e
    Points.here) (Opposite.op (⟨0⟩ : Cube))) true).symm

theorem twice :
    Mode.pull (i := mixed) (S := (action roundTrip).direct family)
      (T := (action roundTrip).direct family)
      ((action roundTrip).directMap_square (X := flags) (Y := flags) (S := family) (T := family)
      (σ := collapse) changed)
      (substitute (i := mixed) (j := mixed) roundTrip
      (X := flags) (Y := flags) (D := family) (E := family) (σ := flipFlags) flipped operations) =
    substitute (i := mixed) (j := mixed) roundTrip
      (X := flags) (Y := flags) (D := family) (E := family) (σ := collapse ≫ flipFlags)
      (a := collapse ≫ flipFlags) (by erw [Functor.map_comp]; exact changed.paste_horiz flipped)
      operations :=
  right_paste (i := mixed) (j := mixed) roundTrip (σ := collapse) (τ := flipFlags)
    (D := family) (E := family) (G := family) changed flipped operations
end Examples.SmoothModeWords
