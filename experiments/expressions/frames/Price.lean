import Limits
import Applications.Stack.PrimitiveCalls

namespace BitFrame
open SquareKit.Author MissingPoint AuthorText Capability FirstOrderCompiler
open Resources.FoldCompiler

structure Bill where
  bits : Nat
  joins : Nat
  copied : Nat
  deriving Repr, DecidableEq

def one (n : Nat) : Bill := ⟨n,0,0⟩

def plus (l r : Bill) : Bill :=
  ⟨l.bits + r.bits, l.joins + r.joins + 1, l.copied + r.copied + l.bits⟩

def estimate (m n : Nat) (t : user_Term) :=
  let a := one (2*m+2)
  let b := one (2*n+2)
  fold (n := user_zero) user_active plus (fun _ _ => plus a b) (plus a a) (plus b b) t

def Counts (x y : Word) (c : BinaryCode) (b : Bill) :=
  binaryValue Bill plus c (one x.length) (one y.length) = b ∧
  (binaryValue Word appendWord c x y).length = b.bits ∧
  bodyCost (fun _ => 1) c = b.joins

theorem combines (x y : Word) (a b : BinaryCode) (p q : Bill)
    (l : Counts x y a p) (r : Counts x y b q) : Counts x y (op a b) (plus p q) := by
  refine ⟨congrArg₂ plus l.1 r.1, ?_, ?_⟩
  · exact List.length_append.trans (congrArg₂ Nat.add l.2.1 r.2.1)
  · exact congrArg Nat.succ (congrArg₂ Nat.add l.2.2 r.2.2)

theorem charges (x y : Word) (t : user_Term) :
    Counts (token false x) (token true y) (Frames.framed t) (estimate x.length y.length t) := by
  have a : Counts (token false x) (token true y) user_X (one (2*x.length+2)) := by
    have e : (token false x).length = 2*x.length+2 := congrArg Nat.succ (bits x)
    exact ⟨congrArg one e, e, rfl⟩
  have b : Counts (token false x) (token true y) user_Y (one (2*y.length+2)) := by
    have e : (token true y).length = 2*y.length+2 := congrArg Nat.succ (bits y)
    exact ⟨congrArg one e, e, rfl⟩
  exact related (Counts (token false x) (token true y))
    (n := user_zero) user_active constant op plus (fun _ _ => op user_X user_Y)
    (fun _ _ => plus (one (2*x.length+2)) (one (2*y.length+2)))
    (combines _ _) (fun _ _ _ _ => combines _ _ _ _ _ _ a b)
    (combines _ _ _ _ _ _ a a) (combines _ _ _ _ _ _ b b) t

theorem calls (x y : Word) (t : user_Term) (s : Tail) :
    StackMachine.Traversal.calls
      ((compile (StackMachine.target _ (binaryMeaning Word appendWord)) (Frames.framed t)).code s) =
      (estimate x.length y.length t).joins :=
  (StackMachine.Traversal.calls_compile _ _ _).trans (charges x y t).2.2

def resets (left : Bool) : Nat → user_Term
  | 0 => need
  | n+1 => if left then user_cat Letter (resets left n) need else user_cat Letter need (resets left n)

#eval estimate 1024 1024 (resets true 15)
#eval estimate 1024 1024 (resets false 15)

end BitFrame
