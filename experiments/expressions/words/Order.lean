import General
import Applications.Stack.Machine

/-! A single binary primitive per target. Its local projection equation
determines the wiring. The stack carries summaries, including its saved tail. -/
namespace Segment
open FirstOrderCompiler

inductive Expr where
  | a | b | c
  | app (left right : Expr)
  deriving Repr

def Expr.fold {X : Type} (op : X → X → X) (x y z : X) : Expr → X
  | .a => x
  | .b => y
  | .c => z
  | .app l r => op (l.fold op x y z) (r.fold op x y z)

def Expr.word (e : Expr) (x y z : Word) := e.fold (· ++ ·) x y z

def Expr.summary (e : Expr) (s : Word) (x y z : Summary s) :=
  e.fold (carry s) x y z

theorem Expr.square (e : Expr) (s x y z : Word) :
    e.summary s (read s x) (read s y) (read s z) = read s (e.word x y z) := by
  unfold summary word
  induction e with
  | app l r hl hr => rw [fold, hl, hr, carry_read, fold]
  | _ => rfl

inductive Order where
  | same | opposite

def Order.wire {X : Type} (o : Order) (x y : X) : X × X :=
  match o with
  | .same => (x,y)
  | .opposite => (y,x)

structure Provider where
  name : String
  op : (s : Word) → Summary s → Summary s → Summary s
  order : Order
  law : ∀ s u v, op s (read s u) (read s v) =
    read s ((order.wire u v).1 ++ (order.wire u v).2)

def forward : Provider := ⟨"carry", carry, .same, carry_read⟩
def backward : Provider := ⟨"roll", roll, .opposite, roll_read⟩

/-- Every cell, including overflow, has a word representative. -/
theorem Provider.adapt (k : Provider) (s : Word) (x y : Summary s) :
    k.op s (k.order.wire x y).1 (k.order.wire x y).2 = carry s x y := by
  obtain ⟨u,rfl⟩ := read_surjective s x
  obtain ⟨v,rfl⟩ := read_surjective s y
  cases h : k.order with
  | same => exact (k.law s u v).trans (by rw [h, carry_read]; rfl)
  | opposite => exact (k.law s v u).trans (by rw [h, carry_read]; rfl)

inductive Gate (k : Provider) : Ty → Ty → Type where
  | combine : Gate k (.prod .base .base) .base

def meaning (k : Provider) (s : Word) :
    {a b : Ty} → Gate k a b → Val (Summary s) a → Val (Summary s) b
  | _, _, .combine, p => k.op s p.1 p.2

abbrev Inputs : Ctx := [.base, .base, .base]

def lower (k : Provider) : Expr → Term (Gate k) Inputs .base
  | .a => .var (.there (.there .here))
  | .b => .var (.there .here)
  | .c => .var .here
  | .app l r =>
    let children := k.order.wire (lower k l) (lower k r)
    .prim .combine (.pair children.1 children.2)

def inputs {X : Type} (x y z : X) : Val X (context Inputs) := ((((),x),y),z)

theorem lower_sound (k : Provider) (e : Expr) (s : Word) (x y z : Summary s) :
    eval (meaning k s) (lower k e) (inputs x y z) = e.summary s x y z := by
  unfold Expr.summary
  induction e with
  | app l r hl hr =>
    have h := k.adapt s (l.fold (carry s) x y z) (r.fold (carry s) x y z)
    cases ho : k.order <;>
      simp only [lower, ho, Order.wire, eval, meaning, hl, hr, Expr.fold] at h ⊢ <;> exact h
  | _ => rfl

def execute (k : Provider) (e : Expr) (s : Word) (x y z : Summary s)
    (t : List Ty) (tail : StackMachine.Stack (Summary s) t) :=
  StackMachine.run (meaning k s)
    ((compile (StackMachine.target (Gate k) (meaning k s)) (lower k e)).code t)
    (inputs x y z,tail)

theorem executed (k : Provider) (e : Expr) (s : Word) (x y z : Summary s)
    (t : List Ty) (tail : StackMachine.Stack (Summary s) t) :
    execute k e s x y z t tail = (e.summary s x y z,tail) := by
  unfold execute
  rw [StackMachine.compile_correct, lower_sound]

theorem projected (k : Provider) (e : Expr) (s x y z : Word) (t : List Ty)
    (tail : StackMachine.Stack (Summary s) t) :
    execute k e s (read s x) (read s y) (read s z) t tail =
      (read s (e.word x y z),tail) := by
  rw [executed, Expr.square]

end Segment

namespace Segment
open FirstOrderCompiler

def Expr.order (e : Expr) : String := e.fold (· ++ ·) "a" "b" "c"

def Provider.listing (k : Provider) (e : Expr) : List String :=
  StackMachine.listing (fun _ => k.name)
    ((compile (StackMachine.target (Gate k) (meaning k [])) (lower k e)).code [])

def Provider.explain (k : Provider) : Expr → String
  | .a => "a"
  | .b => "b"
  | .c => "c"
  | .app l r =>
    let (x,y) := k.order.wire (k.explain l) (k.explain r)
    "(" ++ k.name ++ " " ++ x ++ " " ++ y ++ ")"

end Segment
