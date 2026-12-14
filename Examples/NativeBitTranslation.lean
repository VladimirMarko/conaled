import Examples.NativeBitPolicy
import SquareKit.DependentPairTemplates
import SquareKit.DependentPairTheoryMap

/-! The previous projection compiler acts on the new language by leaving
the six new symbols fixed. Check all resulting rule images. -/
namespace SquareKit.NativeBit
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open Judgment FlagPacket

def translate : SyntaxMap (Ext source) (Ext target) :=
  TemplateMap.liftedSyntax Templates.gTemplate symbols

theorem old (e : PExpr V) :
    translate.act ((includeOld source).act e) =
      (includeOld target).act (projectionToElimination.act e) := by
  exact (TemplateMap.lifted_add Templates.gTemplate e).trans
    (congrArg (includeOld target).act (Templates.gTemplate_act e))

theorem map_old (j : Judgment projectionSignature) :
    (j.map (includeOld source)).map translate =
      (j.map projectionToElimination).map (includeOld target) := by
  have h : (includeOld source).comp translate = projectionToElimination.comp (includeOld target) := by
    unfold SyntaxMap.comp
    congr 1
    funext V e
    exact old e
  rcases j with ⟨V, Γ, φ⟩
  cases φ <;> simp only [Judgment.map, mapForm, Context.map_comp, h, old]

theorem primitive (decl : Declaration)
    (args : (i : Fin decl.bindings.length) →
      Raw projectionSignature (Fin (decl.bindings.get i) ⊕ V)) :
    translate.act (.app (.inl (.declaration decl)) args) =
      .app (.inl (.declaration decl)) (fun i => translate.act (args i)) := by
  exact TemplateMap.identity_operation (S := Ext target) (.inl (.declaration decl))
    (fun i => translate.act (args i))

@[simp] theorem map_index :
    translate.act (indexTy (V := V) source) = indexTy target := by
  change translate.act (.app (.inl (.declaration .N)) _) = _
  rw [primitive]
  congr 1
  funext i
  nomatch i

@[simp] theorem map_fiber (k : Raw projectionSignature V) :
    translate.act (fiber source k) = fiber target (translate.act k) := by
  change translate.act (.app (.inl (.declaration .B)) _) = _
  rw [primitive]
  congr 1
  funext i
  change Fin 1 at i
  fin_cases i
  exact translate.rename Sum.inr k

@[simp] theorem map_bit :
    translate.act (bitTy (V := V)) = bitTy := by
  change Expr.app (S := Ext target) (.inr 0) _ = _
  congr 1
  funext i
  nomatch i

@[simp] theorem map_literal (v : Bool) :
    translate.act (literal (V := V) v) = literal v := by
  cases v
  case' false => change Expr.app (S := Ext target) (.inr 1) _ = _
  case' true => change Expr.app (S := Ext target) (.inr 2) _ = _
  all_goals
    congr 1
    funext i
    nomatch i

@[simp] theorem map_leaf (k : Raw projectionSignature V) (v : Bool) :
    translate.act (leaf k v) = leaf (translate.act k) v := by
  cases v
  case' false => change Expr.app (S := Ext target) (.inr 3) _ = _
  case' true => change Expr.app (S := Ext target) (.inr 4) _ = _
  all_goals
    congr 1
    funext i
    change Fin 1 at i
    fin_cases i
    exact translate.rename Sum.inr k

@[simp] theorem map_branch (k b y n : Raw projectionSignature V) :
    translate.act (branch k b y n) =
      branch (translate.act k) (translate.act b) (translate.act y) (translate.act n) := by
  change Expr.app (S := Ext target) (.inr 5) _ = _
  congr 1
  funext i
  change Fin 4 at i
  fin_cases i <;> exact translate.rename Sum.inr _

theorem map_policy (k b : Raw projectionSignature V) (p : Policy) :
    translate.act (policy k b p) = policy (translate.act k) (translate.act b) p := by
  induction p <;> simp [policy, *]

theorem assertion_image (r : Rule) :
    (assertion source r).map translate = assertion target r := by
  cases r <;> simp only [assertion, keyCtx, highCtx, pairCtx, flagCtx,
    Judgment.map, mapForm, type, term, termEq, Context.map, map_bit, map_index, map_fiber,
    map_literal, map_leaf, map_branch, older, recent, translate.rename, translate.on_var]
  split <;> rfl

def image (l : Label source) : Proof target ((row source l).map translate) := by
  cases l with
  | inl d =>
    change Proof target ((d.1.map (includeOld source)).map translate)
    rw [map_old]
    exact retain target (DependentPairJudgments.compile d.2)
  | inr r =>
    change Proof target ((assertion source r).map translate)
    rw [assertion_image]
    exact Contextual.given (row := row target) (.inr r)

def compiler : TheoryMap (table source) (table target) (Judgment.map translate) :=
  Contextual.interpret translate (core target) (localLaws target) image

def compile {j : Judgment (Ext source)} (d : Proof source j) :
    Proof target (j.map translate) :=
  compiler.transport (fun _ h => Empty.elim h) d

/-- Isolate the effect of declaring the old closed proofs as rows before
allowing any new declarations, syntax or equations. -/
abbrev oldRules :=
  Contextual.rules (fun d : Contextual.Entry (projectionPresentation false) => d.1)

theorem old_only (j : Judgment projectionSignature) :
    Nonempty (Contextual.Closed oldRules j) ↔
      Nonempty (Contextual.Closed (projectionPresentation false) j) := by
  constructor
  · let back := Contextual.recover (TypedSubstitution.fullProjectionStructural false)
      (TypedSubstitution.fullProjectionLocal false)
    exact Nonempty.map (back.transport (fun _ h => Empty.elim h))
  · exact Nonempty.map (fun d =>
      Contextual.given (row := fun e : Contextual.Entry (projectionPresentation false) => e.1)
        ⟨j, d⟩)

theorem retained_order (k b : Raw projectionSignature V) (p : Policy) :
    observe (translate.act (policy k b p)) = some p := by
  rw [map_policy, observe_policy]

end SquareKit.NativeBit
