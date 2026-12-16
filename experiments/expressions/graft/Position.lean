import Calls
import SquareKit.DependentTheoryMaps.Site

namespace SquareKit.ContextualPacket
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport DependentPairTypedClient LanguagePacket
open DependentTheoryMaps.Positions IndependentPacket

abbrev names : Labels projectionSignature Unit := fun _ _ => ()

abbrev body := source (.var m)
abbrev outer : Slots := .inr m
abbrev inner : Slots := .inl 0

theorem owners : uses names () body = [(outer, ()), (inner, ())] := by rfl

abbrev under (e : Input) : Slots → PExpr Slots := Expr.lift (replace e)

theorem unchanged (e : Input) : under e inner = .var inner := rfl
theorem avoid (e : Input) : under e outer = lifted e := rfl

theorem identity (t : PExpr Slots) : Expr.subst (under (.var m)) t = t := by
  have h : under (.var m) = Expr.var := by
    funext v
    cases v with
    | inl => rfl
    | inr v =>
      cases v with
      | inl i => obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
      | inr h => exact h.elim
  rw [h, Expr.subst_id]

theorem compose (t : PExpr Slots) (e f : Input) :
    Expr.subst (under f) (Expr.subst (under e) t) =
      Expr.subst (under (plug e f)) t := by
  rw [Expr.subst_comp]
  congr 1
  funext v
  cases v with
  | inl => rfl
  | inr v =>
    change Expr.subst (under f) (lifted e) = lifted (plug e f)
    unfold lifted
    rw [Expr.subst_rename, ← IncrementalCompositional.expression_replace, Expr.rename_subst]
    rfl

theorem through (e : Input) : Expr.subst (under e) body = source e := by
  have h := expanded (.var m) e
  exact (Form.term.inj h).1

theorem free_payload (e : Input) :
    uses names () (source e) = uses names () (lifted e) ++ [(inner, ())] := by
  rw [← through, uses_subst, owners]
  rfl

def payloadSite (e : Input) : Site projectionSignature (source e) inner :=
  (Site.select names () () (uses names () (lifted e)) [] (free_payload e)).val

theorem edit_payload (e : Input) (v : Slots) :
    uses names () ((payloadSite e).edit v) = uses names () (lifted e) ++ [(v, ())] :=
  (Site.select names () () (uses names () (lifted e)) [] (free_payload e)).property.2 v

end SquareKit.ContextualPacket
