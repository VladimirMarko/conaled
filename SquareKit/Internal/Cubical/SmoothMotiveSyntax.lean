import SquareKit.Internal.Cubical.SmoothDatumSyntax

/-! In the scope of crisp x, y and p from x to y, form paths between
terms of Code (box x) (box y). The index of a term gives its restriction
to y = x and p = refl, where the datum is checked. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.Motive
open Datum
universe v

abbrev Heads := Node → Type v

inductive Term (I : Heads.{v}) : Node → Type v where
  | var {i} (x : I i) : Term I i
  | box : Term I .boxRefl
  | encodeBoxPath : Term I (.encode .boxPath)

structure Scope where
  heads : Heads.{v}
  lines : Variables.{v}

structure Input (U : Scope.{v}) (i j : Node) where
  left : Term U.heads i
  right : Term U.heads j
  datum : Expr U.lines i j

structure Substitution (U V : Scope.{v}) where
  heads : ∀ {i}, U.heads i → Term V.heads i
  lines : Assignment U.lines V.lines

variable {U V W : Scope.{v}} {i j : Node}
    (f : Substitution U V) (g : Substitution V W)

def Term.subst : Term U.heads i → Term V.heads i
  | .var x => f.heads x
  | .box => .box
  | .encodeBoxPath => .encodeBoxPath

def Input.subst (a : Input U i j) : Input V i j :=
  ⟨a.left.subst f, a.right.subst f, a.datum.subst f.lines⟩

def identity (U : Scope.{v}) : Substitution U U :=
  ⟨fun x => .var x, Datum.identity U.lines⟩

def Substitution.paste : Substitution U W :=
  ⟨fun x => (f.heads x).subst g, Datum.paste f.lines g.lines⟩

theorem Term.unit (t : Term U.heads i) : t.subst (identity U) = t := by
  cases t <;> rfl

theorem Term.paste (t : Term U.heads i) :
    (t.subst f).subst g = t.subst (f.paste g) := by
  cases t <;> rfl

theorem Input.unit (a : Input U i j) : a.subst (identity U) = a := by
  cases a with
  | mk l r d => simp only [subst, Term.unit, show (identity U).lines = Datum.identity U.lines from rfl, Expr.unit]

theorem Input.paste (a : Input U i j) : (a.subst f).subst g = a.subst (f.paste g) := by
  cases a with
  | mk l r d => simp only [subst, Term.paste, Expr.paste]; rfl

def recovery (U : Scope.{v}) : Input U (.encode .boxPath) .boxRefl :=
  ⟨.encodeBoxPath, .box, composite U.lines⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.Motive
