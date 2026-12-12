import SquareKit.Internal.Cubical.SmoothCrispPair
import SquareKit.Internal.Cubical.SmoothFlatPaste

/-! Choose the crisp rule once over the local decoder with two variable endpoints. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Pair
open CategoryTheory Limits IndexedTree Points Mixed Decoding
universe u
variable {A V : Ordinary.{u}} {p : A ⟶ V} {B : Ordinary.{u}} {L : Presheaf.Context.{u}}
    {q : B ⟶ δ L} {m : B ⟶ A} {n : δ L ⟶ V} {b : Bool → (δ L ⟶ B)}
    (h : IsPullback m q p n) (hb : ∀ j, b j ≫ q = 𝟙 _)

abbrev Rule (p : A ⟶ V) := Exchange (display p) (ends p)
abbrev left := onSource (lift_square p h hb) (lift_end p h hb) hb (over p)
abbrev right := onTarget (lift_square p h hb) (lift_end p h hb)

theorem apply_rule (r : Rule p) :
    ∃ e : Exchange q b, r.inverse.Restricts e.inverse (left h hb) (right h hb) :=
  Exchange.restrict_exists (lift_square p h hb) (lift_end p h hb) hb (over p) r

theorem unique (r : Rule p) {e e' : Exchange q b}
    (s : r.inverse.Restricts e.inverse (left h hb) (right h hb))
    (t : r.inverse.Restricts e'.inverse (left h hb) (right h hb)) : e = e' := by
  exact Exchange.unique (lift_square p h hb) (lift_end p h hb) hb (over p) s t

def localRule : Rule localMap.{u} :=
  Classical.choice (exchange_small
    (SmallFibers.pull (universal_small (forgetPatch ≫ underlying)) (square localMap))
    (Composition.pull_lawful local_lawful (square localMap)) (over localMap))

section
variable {L : Presheaf.Context.{u+1}} {B : Ordinary.{u+1}} (q : B ⟶ δ L)
    (b : Bool → (δ L ⟶ B)) (hb : ∀ j, b j ≫ q = 𝟙 _)
    (R : Patching (Projection.ofMap q)) {F : Composition q} (hF : F.Lawful)
    (s : SmallFibers.{u+1, u} q)

theorem local_instance :
    ∃ e : Exchange q b, localRule.inverse.Restricts e.inverse
      (left (local_large q s R hF) hb) (right (local_large q s R hF) hb) :=
  apply_rule (local_large q s R hF) hb localRule
end
end SquareKit.Cubical.SmoothModes.Flat.Pair
