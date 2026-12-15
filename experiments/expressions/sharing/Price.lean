import Emit
import Applications.Stack.Uniform
import Applications.Stack.PrimitiveCalls

namespace ScopedSharing

open FirstOrderCompiler ScopedFamily SquareKit.Author StackMachine

open StackMachine.Traversal (calls calls_compile)

open Resources.FoldCompiler (bodyCost)

variable {A : Type}

theorem loop_calls (f : A → A → A) (p : Code n) (b : Code (n+1)) (k : Nat) (s : Tail) :
    calls ((compile (target _ (binaryMeaning A f)) (loop p b k)).code s) =
      bodyCost (fun _ => 1) p + 1 + k * bodyCost (fun _ => 1) b := by
  rw [calls_compile]
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; rfl
  | succ k ih =>
    change bodyCost _ (loop p b k) + _ = _
    rw [ih, Nat.succ_mul, Nat.add_assoc]
    rfl

def steps (f : A → A → A) (t : Code n) (s : Tail) :=
  ((compile (target _ (binaryMeaning A f)) t).code s).instructions

theorem twice_steps (f : A → A → A) (p : Code n) (s : Tail) :
    steps f (twice p) s = steps f p s + 17 := by
  let op := @binaryMeaning A f
  change (((compile (target _ (@op)) p.sharePair).code s).append (.cons (.primitive _) .nil)).instructions = _
  rw [Program.instructions_append, Term.sharePair, instructions_letE]
  change steps f p s + 7 + 9 + 1 = _
  omega

theorem loop_steps (f : A → A → A) (p : Code n) (b : Code (n+1)) (k : Nat) (s : Tail) :
    steps f (loop p b k) s = steps f p s + 17 + k * (7 + steps f b s) := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; exact twice_steps f p s
  | succ k ih =>
    have h : steps f (loop p b (k+1)) s = steps f (loop p b k) s + 7 + steps f b s :=
      instructions_letE (binaryMeaning A f) (loop p b k) b s
    rw [h, ih, Nat.succ_mul]
    omega

end ScopedSharing
