import Init

/-! Open path expressions in Code at a boxed diagonal. Endpoints record
which encoded path occurs, so composition checks its middle term. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.Datum
universe v

inductive BoxLine where
  | boxPath
  | refl

inductive Node where
  | encode (t : BoxLine)
  | boxRefl

abbrev Variables := Node → Node → Type v

inductive Expr (I : Variables.{v}) : Node → Node → Type v where
  | var {i j} (x : I i j) : Expr I i j
  | refl (i) : Expr I i i
  | mapBeta : Expr I (.encode .boxPath) (.encode .refl)
  | encodeRefl : Expr I (.encode .refl) .boxRefl
  | symm {i j} (e : Expr I i j) : Expr I j i
  | comp {i j k} (e : Expr I i j) (f : Expr I j k) : Expr I i k

abbrev Assignment (I J : Variables.{v}) := ∀ {i j}, I i j → Expr J i j

variable {I J K : Variables.{v}} {i j : Node}
    (f : Assignment I J) (g : Assignment J K)

def Expr.subst (f : Assignment I J) : {i j : Node} → Expr I i j → Expr J i j
  | _, _, .var x => f x
  | _, _, .refl a => .refl a
  | _, _, .mapBeta => .mapBeta
  | _, _, .encodeRefl => .encodeRefl
  | _, _, .symm e => .symm (e.subst f)
  | _, _, .comp e d => .comp (e.subst f) (d.subst f)

def identity (I : Variables.{v}) : Assignment I I := fun x => .var x
def paste : Assignment I K := fun x => (f x).subst g

theorem Expr.unit (e : Expr I i j) : e.subst (identity I) = e := by
  induction e <;> simp only [subst, identity, *]

theorem Expr.paste (e : Expr I i j) :
    (e.subst f).subst g = e.subst (Datum.paste f g) := by
  induction e <;> simp only [subst, Datum.paste, *]

def composite (I : Variables.{v}) : Expr I (.encode .boxPath) .boxRefl :=
  .comp .mapBeta .encodeRefl

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.Datum
