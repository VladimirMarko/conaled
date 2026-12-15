import SquareKit.FirstOrderRestriction
import SquareKit.FirstOrderContext
import Examples.LanguagePacket

/-! Open substitution under a let, with an observable capture control. -/
namespace SquareKit.FirstOrderContext
open FirstOrderCompiler LanguagePacket
open FirstOrderCompiler.Term (Sub subst liftSub)

abbrev one : Ctx := [.base]

def change (p : Op .base .base) : Sub Op one one :=
  Sub.pair Sub.terminal (.prim p (.var .here))

def shift : Sub Op one one := change .succ
def double : Sub Op one one := change .twice

/-- Bind the successor, but keep both the free and the new variable. -/
def program : Term Op one (.prod .base .base) :=
  .letE (.prim .succ (.var .here)) (.pair (.var (.there .here)) (.var .here))

theorem one_pass :
    subst double (subst shift program) = subst (Sub.comp shift double) program :=
  Term.subst_comp shift double program

theorem lift_combinators :
    @Eq (Sub Op (.base :: one) (.base :: one)) (liftSub (Sub.comp shift double))
      (Sub.pair (Sub.comp (Sub.comp shift double) Sub.drop) (.var .here)) :=
  Sub.lift_pair _

theorem staged (s t : Sub Op one one) (n : Nat) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run denote ((compile (StackMachine.target Op denote)
      (subst t (subst s program))).code tail) (((), n), z) =
      (eval denote program (Sub.pull denote s (Sub.pull denote t ((), n))), z) := by
  rw [StackMachine.compile_correct, Term.subst_comp, Sub.eval_substitution, Sub.pull_comp]

theorem orders (n : Nat) :
    eval denote (subst double (subst shift program)) ((), n) = (2*n+1, 2*n+2) ∧
    eval denote (subst shift (subst double program)) ((), n) = (2*(n+1), 2*(n+1)+1) :=
  ⟨rfl, rfl⟩

theorem order_detected (n : Nat) :
    eval denote (subst double (subst shift program)) ((), n) ≠
      eval denote (subst shift (subst double program)) ((), n) := by
  rw [(orders n).1, (orders n).2]
  intro h
  have := congrArg Prod.fst h
  dsimp only at this
  omega

/-- A mistaken lift that reads the nearest variable twice is still well typed. -/
def captured : Term Op one (.prod .base .base) :=
  .letE (.prim .succ (.var .here)) (.pair (.var .here) (.var .here))

example : eval denote (subst double (subst shift program)) ((), 2) = (5,6) ∧
    eval denote (subst double (subst shift captured)) ((), 2) = (6,6) := ⟨rfl, rfl⟩

/-- The beta law for let can preserve evaluation while changing the tree. -/
theorem same_observation (n : Nat) :
    eval denote (Term.letE (.var .here) (.var .here)) (Γ := one) (a := .base) ((), n) =
      eval denote (Term.var .here) (Γ := one) (a := .base) ((), n) := rfl

example : (Term.letE (.var .here) (.var .here) : Term Op one .base) ≠
    Term.var .here := by intro h; cases h

/-- Inserting and then removing a spare outer slot passes the inner binder
without changing either reference. -/
theorem recover_program :
    Term.restrict Term.forget (Term.rename (fun v => .there (b := .base) v) program) =
      some program :=
  (Term.forget_iff _ _).mpr rfl

/-- The original input occurs under the let and in its right-hand side. -/
theorem needs_input : Term.restrict Term.forget program = none := rfl

/-- Even a reference exclusively under a let is detected. -/
example : Term.restrict Term.forget
    (Term.letE .unit (.var (.there .here)) : Term Op one .base) = none := rfl
end SquareKit.FirstOrderContext
