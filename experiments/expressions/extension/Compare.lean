import Impression
import Postcard

namespace Impressions
open SingleDraw OpenFold.Checked SquareKit.Author SquareKit.DependentTheoryMaps

def toSum : OperationMap Postcard.lang sig where
  operation s a := match s with
    | .old k => .app (.inl k) a
    | .imprint => .app (.inr ()) a
  natural := by intro V W f s a; cases s <;> rfl

theorem agreement (V : Type) (ρ : V → Command) (t : Postcard.Tree V) :
    meaningOf sig Command first.direct V ρ (toSum.act t) =
      meaningOf Postcard.lang Command Postcard.direct V ρ t :=
  UnaryBody.meaning_map toSum Postcard.direct first.direct
    (by intro W env s xs; cases s <;> rfl) V ρ t

theorem original {V : Type} (t : Ordinary.Tree V) :
    toSum.act (Postcard.embed t) = old.act t := by
  induction t with
  | var => rfl
  | app s xs ih =>
    simp only [Postcard.embed, OperationMap.act, toSum, old, inclusion]
    congr 1
    exact funext ih

end Impressions
