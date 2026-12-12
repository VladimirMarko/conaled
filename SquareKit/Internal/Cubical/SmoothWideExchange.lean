import SquareKit.Internal.Cubical.SmoothWideClassification
import SquareKit.Internal.Cubical.SmoothCrispSubstitution

/-! Choose exchange once at the raised decoder in a common ambient universe. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.Pair
open CategoryTheory Points Mixed Decoding
universe u v

abbrev raised := decoderOps.up.{u+1, v}
abbrev raisedMap := raise.{u+1, v}.map localMap.{u}
abbrev raisedLaw := Composition.pull_lawful raised.{u, v}.lawful (square raisedMap)

def wideRule : Rule raisedMap.{u, v} :=
  Classical.choice (exchange raisedLaw (over _))

variable {L : Presheaf.Context.{max (u+1) v}} {B : Ordinary.{max (u+1) v}} {q : B ⟶ δ L}
    (b : Bool → (δ L ⟶ B)) (hb : ∀ j, b j ≫ q = 𝟙 _)
    (P : LocalOperations q) (s : SmallFibers.{max (u+1) v, u} q)

theorem wide_instance :
    ∃ e : Exchange q b, wideRule.{u, v}.inverse.Restricts e.inverse
      (left (Wide.localFamily.{u, v} s P).square hb)
      (right (Wide.localFamily.{u, v} s P).square hb) :=
  apply_rule _ hb wideRule
end SquareKit.Cubical.SmoothModes.Flat.Pair
