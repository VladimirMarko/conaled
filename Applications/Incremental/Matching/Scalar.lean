import Applications.Incremental.Matching.Bags
import SquareKit.FirstOrderRepresentation

/-! Interpret the same first-order arithmetic body once in a tree
algebra. Both repair strategies use that tree, including repeated
uses of a let-bound subexpression. -/
namespace Incremental.Matching
open FirstOrderCompiler FirstOrderCompiler.Representation
abbrev Body := Term Arithmetic.Prim [.prod .base .base] .base

inductive Op where
  | plus | times
  deriving Repr, DecidableEq

def Op.map : Op → Map (product (additive ℤ) (additive ℤ)) (additive ℤ)
  | .plus => addMap ℤ
  | .times => mulMap ℤ

inductive Expr where
  | arg (right : Bool)
  | lit (k : ℤ)
  | node (op : Op) (l r : Expr)
  deriving Repr

def treeOps : Representation.Algebra Arithmetic.Prim Expr
  | _,_,.literal k,_ => .lit k
  | _,_,.neg,x => .node .times (.lit (-1)) x
  | _,_,.add,p => .node .plus p.1 p.2
  | _,_,.mul,p => .node .times p.1 p.2

def lower (b : Body) : Expr := eval treeOps b ((),(.arg false,.arg true))

def value (x : Counts) : Expr → ℤ
  | .lit k => k
  | .arg r => if r then x.2 else x.1
  | .node op l r => op.map.run (value x l,value x r)

def denote (b : Body) (x : Counts) : ℤ := eval Arithmetic.meaning b ((),x)

theorem lower_eq (b : Body) (x : Counts) : value x (lower b) = denote b x := by
  have h : Preserves treeOps (Arithmetic.meaning (R := ℤ)) (value x) := by
    intro a c p y
    cases p with
    | literal k => exact Int.cast_id.symm
    | neg => exact neg_one_mul _
    | add | mul => rfl
  exact natural_realize b _ _ _ _ _ h (.arg false,.arg true)

def dual (x d : Counts) : Expr → ℤ × ℤ
  | .lit k => (k,0)
  | .arg r => if r then (x.2,d.2) else (x.1,d.1)
  | .node op l r =>
    let a := dual x d l
    let b := dual x d r
    (op.map.run (a.1,b.1),op.map.change (a.1,b.1) (a.2,b.2))

theorem dual_eq (x d : Counts) (e : Expr) :
    (dual x d e).1 = value x e ∧ value x e + (dual x d e).2 = value (x+d) e := by
  induction e with
  | lit => exact ⟨rfl,add_zero _⟩
  | arg r => cases r <;> exact ⟨rfl,rfl⟩
  | node op l r il ir =>
    simp only [dual,value,il.1,ir.1]
    have h := op.map.correct (value x l,value x r) ((dual x d l).2,(dual x d r).2)
    dsimp only [product,additive] at h
    rw [il.2,ir.2] at h
    exact ⟨trivial,h⟩

/-- A per-key calculation produces its initial contribution, then
only differences. The bag index retains the two counts separately. -/
structure Rule (S : Type) where
  start : Counts → S × ℤ
  step : Counts → Counts → S → S × ℤ

def Sound {S : Type} (b : Body) (r : Rule S) :=
  (∀ x, (r.start x).2 = denote b x) ∧
  ∀ x d, let z := r.step x d (r.start x).1
         z.1 = (r.start (x+d)).1 ∧ denote b x + z.2 = denote b (x+d)

def algebra (e : Expr) : Rule Unit where
  start x := ((),value x e)
  step x d _ := ((),(dual x d e).2)

theorem algebra_sound (b : Body) : Sound b (algebra (lower b)) := by
  refine ⟨lower_eq b,fun x d => ⟨rfl,?_⟩⟩
  rw [← lower_eq,← lower_eq]
  exact (dual_eq x d _).2

def cross : Body := .prim .mul (.pair Arithmetic.x Arithmetic.y)
def square : Body := .prim .mul (.pair Arithmetic.x Arithmetic.x)

def direct : Rule Unit where
  start x := ((),x.1*x.2)
  step x d _ :=
    let a := if d.1 = 0 then 0 else d.1*x.2
    let b := if d.2 = 0 then 0 else (x.1+d.1)*d.2
    ((),a+b)

theorem direct_sound : Sound cross direct := by
  refine ⟨fun _ => rfl,fun x d => ⟨rfl,?_⟩⟩
  change x.1*x.2 + ((if d.1 = 0 then 0 else d.1*x.2) +
    (if d.2 = 0 then 0 else (x.1+d.1)*d.2)) = (x.1+d.1)*(x.2+d.2)
  split_ifs <;> try simp_all
  all_goals ring
end Incremental.Matching
