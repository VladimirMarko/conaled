import SquareKit.Internal.Cubical.SmoothCrispInputs
import SquareKit.Internal.Cubical.SmoothCrispLift

/-! One choice of inducer at the generic family and branch. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling
universe u
variable {A K : Context.{u}} {D M : Ordinary.{u}} (p : A ⟶ K) (θ : δ (V p) ⟶ D) {q : M ⟶ D}
    {F : Composition q} (hF : F.Lawful)

def induce := (mixed_lift (π := delta (last p θ q)) hF (v := family p θ q) (datum_over p θ q)).choose

theorem on_box : delta (j (last p θ q)) ≫ induce p θ hF = datum p θ q :=
  (mixed_lift (π := delta (last p θ q)) hF (v := family p θ q) (datum_over p θ q)).choose_spec.1

theorem induce_over : induce p θ hF ≫ q = family p θ q :=
  (mixed_lift (π := delta (last p θ q)) hF (v := family p θ q) (datum_over p θ q)).choose_spec.2
end SquareKit.Cubical.SmoothModes.Crisp
