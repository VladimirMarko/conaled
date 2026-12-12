import SquareKit.Internal.Cubical.SmoothCrispArgument
import SquareKit.Internal.Cubical.SmoothDescendedAction

/-! A crisp family of motives, followed by a crisp dependent branch. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling
universe u
variable {A K : Context.{u}} {D M : Ordinary.{u}} (p : A ⟶ K) (q : M ⟶ D)

theorem point_square {B L : Context.{u}} {m : B ⟶ A} {r : B ⟶ L} {σ : L ⟶ K}
    (e : IsPullback m r p σ) :
    IsPullback ((action e.w).app here) (base r) (base p) σ :=
  (action_square e).app here

abbrev motives (D : Ordinary.{u}) := parameter (base p) (toUnit _) (toUnit D)
abbrev first (D : Ordinary.{u}) := pullback.snd p (motives p D)
abbrev original (D : Ordinary.{u}) := pullback.fst p (motives p D)
theorem first_square (D : Ordinary.{u}) : IsPullback (original p D) (first p D) p (motives p D) :=
  IsPullback.of_hasPullback _ _

def motive (D : Ordinary.{u}) : δ (V (first p D)) ⟶ D :=
  applyAt (point_square p (first_square p D)) (i := toUnit (δ (V p))) (q := toUnit D)
    (𝟙 _) (Category.id_comp _)
end SquareKit.Cubical.SmoothModes.Crisp
