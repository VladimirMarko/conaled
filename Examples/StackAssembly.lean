import Applications.Stack.Assembly
import Applications.Stack.AssemblyCost
import Examples.CompactSupport

/-! Left extensions, shared doubling and balanced trees. -/
namespace StackMachine.Assembly.Example
open FirstOrderCompiler Support.Example

theorem binary (x y : T) : estimate (combine x y) =
    ⟨(estimate x).size + (estimate y).size + 8,
      (estimate x).visits + (estimate y).visits + 2*(estimate x).size + 4*(estimate y).size + 17⟩ := by
  change Work.comp .one (.pair (estimate x) (estimate y)) = _
  simp only [Work.pair_eq,Work.comp,Work.one]
  congr 1; omega

def skew : Nat → T
  | 0 => .var .here
  | n+1 => combine (skew n) (.var .here)

theorem skew_work (n : Nat) : estimate (skew n) = ⟨9*n+1,9*n*n+14*n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [skew,binary,ih]
    change Work.mk (9*n+1+1+8) (9*n*n+14*n+0+2*(9*n+1)+4*1+17) = _
    simp only [Nat.mul_succ,Nat.add_mul]
    congr 1; omega

theorem shared_work (n : Nat) : estimate (shared n) = ⟨17*n+1,34*n*n+10*n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shared,let_work,ih]
    change Work.mk (17*n+1+10+7) (34*n*n+10*n+23+4*(17*n+1)+17) = _
    simp only [Nat.mul_succ,Nat.add_mul]
    congr 1; omega

theorem balanced_work (n : Nat) :
    (estimate (tree n)).size + 8 = 9 * 2^n ∧
    (estimate (tree n)).visits + 31 * 2^n = 27*n*2^n + 31 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [tree,binary,pow_succ]
    dsimp only
    rw [Nat.mul_succ 27 n, Nat.add_mul, ← Nat.mul_assoc (27*n)]
    constructor <;> omega
end StackMachine.Assembly.Example

namespace StackMachine.Assembly.Example
open FirstOrderCompiler Support.Example

def repeatLeft : Nat → Program SmallOp .base s b u → Program SmallOp (context [.base]) s b u
  | 0, p => .cons .snd p
  | n+1, p => .cons .dup (.cons .swap (.cons .push (.cons .snd (.cons .pop
    (.cons .swap (.cons .push (repeatLeft n (.cons .pop
      (.cons (.primitive ⟨.pairOp,rfl⟩) p)))))))))

theorem repeated (n : Nat) (p : Program SmallOp .base s b u) :
    repeatLeft n p = compile (build SmallOp) (skew n) p := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [repeatLeft,ih]
    rfl

def nested : T :=
  .letE (skew 1) (.letE (combine (.var .here) (.var (.there .here)))
    (combine (.var (.there (.there .here))) (.var .here)))

def interpret (f : Nat → Nat → Nat) : {a b : Ty} → SmallOp a b → Val Nat a → Val Nat b
  | _, _, ⟨.pairOp,_⟩, x => f x.1 x.2
  | _, _, ⟨.pointOp,h⟩, _ => by contradiction

theorem popped (s : List Ty) (z : Stack Nat s) (y : Nat) :
    run (interpret (fun l r => 2*l+r))
      (compile (build SmallOp) nested (.cons .pop .nil : Program SmallOp .base (.base :: s) (.prod .base .base) s))
      (((),1),(y,z)) = ((9,y),z) := by
  rw [emit_eq,run_append,compileCode_correct]
  rfl

example : walk nested = 17 := by decide

end StackMachine.Assembly.Example

namespace StackMachine.Assembly.Example
open FirstOrderCompiler Support.Example

theorem compact_work (n : Nat) :
    estimate (Support.compact policy (withDead n) (admitted n)) =
      ⟨17*n+10,34*n*n+44*n+23⟩ := by
  refine (congrArg estimate (retained n)).trans ?_
  change Work.comp .one (.pair (estimate (shared n)) .one) = _
  simp only [Work.pair_eq,Work.comp,Work.one,shared_work]
  congr 1; omega

end StackMachine.Assembly.Example
