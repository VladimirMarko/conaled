import Sections
import SquareKit.DependentPairTemplates
import SquareKit.DependentTemplateSemantics

namespace SquareKit.PendingIndex
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport DependentPairTypedClient IndependentPacket
open ContextualPacket LanguagePacket

abbrev unary : Metavariables := ⟨1, fun _ => 1⟩
abbrev Raw := Expr (extend projectionSignature unary)
abbrev Assign := Assignment projectionSignature unary Slots

/-- The solution cannot mention either caller variable. -/
def solve (k : Input) : Assign := fun _ =>
  Expr.rename (Sum.map id Empty.elim) k.expression

def pending : Raw Slots := .app (.inr 0) (fun _ => .var (.inr outer))

def route : Slots → Raw Slots
  | .inl _ => .var inner
  | .inr _ => pending

def schema := Expr.subst route ((TemplateMap.addSymbols projectionSignature unary).act body)

theorem remove {X Y : Type} (σ : X → Expr projectionSignature Y)
    (a : Assignment projectionSignature unary Y) (e : PExpr X) :
    instantiate σ a ((TemplateMap.addSymbols projectionSignature unary).act e) =
      Expr.subst σ e := by
  induction e generalizing Y with
  | var => rfl
  | app s es ih =>
    change Expr.app s (fun i => instantiate (Expr.lift σ) (a.weaken _)
      ((TemplateMap.addSymbols projectionSignature unary).act (es i))) = _
    rw [Expr.subst]
    congr 1
    funext i
    exact ih i _ _

theorem applied (k a : Input) :
    instantiate (under a) (solve k) pending = lifted (plug k a) := by
  unfold pending solve lifted
  change Expr.subst (Sum.elim (fun _ : Fin 1 => lifted a) Expr.var)
    (Expr.rename (Sum.map id (Empty.elim : Empty → Slots)) k.expression) = _
  rw [Expr.subst_rename, ← IncrementalCompositional.expression_replace,
    Expr.rename_subst]
  congr 1
  funext v
  cases v with
  | inl => rfl
  | inr h => exact h.elim

theorem solved (k a : Input) :
    instantiate (under a) (solve k) schema = source (plug k a) := by
  rw [schema, instantiate_input_subst, remove, ← through]
  congr 1
  funext v
  cases v with
  | inl i => obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
  | inr => exact applied k a

/-- Translate the open term once. Filling the translated body and inputs
reproduces the ordinary target expression. -/
def translated := (TemplateMap.liftedSyntax Templates.gTemplate unary).act schema

theorem translate (k a : Input) :
    instantiate (fun x => projectionToElimination.act (under a x))
      (fun j => projectionToElimination.act (solve k j)) translated =
      target (indexCode (plug k a)) := by
  have h := TemplateMap.instantiate_lifted Templates.gTemplate (under a) (solve k) schema
  simp only [Templates.gTemplate_act, solved] at h
  exact h.trans (exact_quote _)

theorem interpret {D : Type} (model : Contextual.Algebra projectionSignature D)
    (ρ : Slots → D) (k a : Input) :
    (model.augment (model.interpretArgs ρ (solve k))).eval
      (fun x => model.eval ρ (under a x)) schema =
    model.eval ρ (source (plug k a)) := by
  rw [← Contextual.Algebra.eval_instantiate, solved]

end SquareKit.PendingIndex
