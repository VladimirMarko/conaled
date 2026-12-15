import Repeated
import SquareKit.FirstOrderRestriction
import Applications.Resources.FirstOrderSharing

namespace ScopedSharing

open FirstOrderCompiler ScopedFamily SquareKit.Author

def ctx : Nat → Ctx
  | 0 => [.prod .base .base]
  | n+1 => .base :: ctx n

abbrev Code (n : Nat) := Term (SquareKit.FiniteTheory.Op binarySig) (ctx n) .base

def twice (p : Code n) : Code n := .prim (.call _ declared) p.sharePair

/-- Each application gets the same outer environment and a fresh slot. -/
def loop (p : Code n) (b : Code (n+1)) : Nat → Code n
  | 0 => twice p
  | k+1 => .letE (loop p b k) b

/-- With a positive count, a body that came from the outer context can
be returned directly. Delay the seed so that this case does not build it. -/
def localCode (prune : Bool) (k : Nat) (p : Unit → Code n) (b : Code (n+1)) : Code n :=
  if prune && k != 0 then
    match Term.restrict Term.forget b with
    | some t => t
    | none => loop (p ()) b k
  else loop (p ()) b k

/-- Lower the chosen tree directly. A body refers to a slot, never the
expanded syntax of the previous iteration. -/
def emit (prune : Bool) (k : Nat) : {n : Nat} → Tree n → Code n
  | _, .input i => if i then secondArg binarySig else firstArg binarySig
  | _, .here => .var .here
  | _, .outer t => Term.rename (fun v => .there v) (emit prune k t)
  | _, .cat l r => .prim (.call _ declared) (.pair (emit prune k l) (emit prune k r))
  | _, .bind p b => localCode prune k (fun _ => emit prune k p) (emit prune k b)

variable {A : Type} (f : A → A → A)

def val (t : Code n) (ρ : Val A (context (ctx n))) := eval (binaryMeaning A f) t ρ

theorem loop_value (p : Code n) (b : Code (n+1)) (k : Nat) (ρ : Val A (context (ctx n))) :
    val f (loop p b k) ρ =
      (fun x => val f b (ρ,x))^[k] (f (val f p ρ) (val f p ρ)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem local_value (p : Unit → Code n) (b : Code (n+1)) (k : Nat) (prune : Bool)
    (ρ : Val A (context (ctx n))) :
    val f (localCode prune k p b) ρ = val f (loop (p ()) b k) ρ := by
  unfold localCode
  split
  · rename_i h
    split
    · rename_i t eq
      have e := (Term.forget_iff b t).mp eq
      subst b
      cases k with
      | zero => simp at h
      | succ k =>
        exact (Term.eval_rename (binaryMeaning A f) t (fun v => .there v)
          ρ (ρ,val f (loop (p ()) (Term.rename (fun v => .there v) t) k) ρ) (fun _ => rfl)).symm
    · rfl
  · rfl

open IterationCost

def env : {n : Nat} → Val A (context (ctx n)) → Slot n → A
  | 0, ρ => fun (i : Bool) => if i then ρ.2.2 else ρ.2.1
  | _+1, ρ => extend (env ρ.1) ρ.2

theorem repeat_value (k : Nat) (s : A) (b : A → A) :
    b^[k] (f s s) = (repeated k).eval f s b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem emit_value (prune : Bool) (k : Nat) (t : ScopedFamily.Tree n) (ρ : Val A (context (ctx n))) :
    val f (emit prune k t) ρ = t.read (repeated k) f (env ρ) := by
  induction t with
  | input i => cases i <;> rfl
  | here => rfl
  | outer t ih =>
    exact (Term.eval_rename (binaryMeaning A f) (emit prune k t) (fun v => .there v)
      ρ.1 ρ (fun _ => rfl)).trans (ih ρ.1)
  | cat l r ih jh => exact congrArg₂ f (ih ρ) (jh ρ)
  | bind p b ih jh =>
    rw [emit, local_value, loop_value, repeat_value, ih, ScopedFamily.Tree.read]
    congr 1
    funext x
    exact jh (ρ,x)

theorem execute (prune : Bool) (k : Nat) (t : ScopedFamily.Tree 0) (s : Tail) (x y : A)
    (z : StackMachine.Stack A s) :
    binaryRun A f s (emit prune k t) x y z = ((Plan.mk t (repeated k)).value f x y, z) := by
  refine (executes A f s _ x y z).trans ?_
  exact congrArg (fun w => (w,z)) (emit_value f prune k t ((),x,y))

end ScopedSharing
