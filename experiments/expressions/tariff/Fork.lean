import OrdinaryCore
import Applications.Stack.Retain
import SquareKit.FirstOrderSubstitution

namespace Fork
open FirstOrderCompiler ScopedFamily SquareKit.Author ScopedSharing AuthorText StackMachine

def fromRecipe (r : Recipe) (p : Code n) (b : Code (n+1)) : Code n :=
  .letE p (r.eval (A := Code (n+1)) Ordinary.join (.var .here) (fun x => .letE x (Ordinary.lifted b)))

theorem recover_open (h : Handler) (law : user_Natural h) (p : Code n) (b : Code (n+1)) :
    fromRecipe (quoteHandler h) p b = Ordinary.localH h p b :=
  congrArg (fun t => Term.letE p t) (SuppliedLaw.derive h law (Code (n+1)) Ordinary.join
    (.var .here) (fun x => .letE x (Ordinary.lifted b)))

theorem same_code (p : Code n) (b : Code (n+1)) :
    fromRecipe SuppliedLaw.plan.action p b = Ordinary.localH user_active p b :=
  recover_open user_active user_activeLaw p b

example : SuppliedLaw.plan.action = .pair (.body .seed) (.body .seed) := rfl

abbrev Ops := SquareKit.FiniteTheory.Op binarySig

def finish (s : Tail) : Program Ops .base s .base s :=
  .cons .dup (.cons (.primitive (.call _ declared)) .nil)

def substCode (p : Code n) (b : Code (n+1)) := Term.subst (Term.single p) b

inductive Choice where
  | inlineSeed
  | retainSeed
  | bindSeed
  deriving DecidableEq, Repr

def block (p : Code n) (b : Code (n+1)) (s : Tail) :
    Choice → Program Ops (context (ctx n)) s .base s
  | .inlineSeed => compileCode (substCode p b) s
  | .retainSeed => (retain p s).append (compileCode b s)
  | .bindSeed => compileCode (.letE p b) s

def emitFork (p : Code n) (b : Code (n+1)) (s : Tail) (c : Choice) :=
  (block p b s c).append (finish s)

theorem run_fork {A : Type} (f : A → A → A) (p : Code n) (b : Code (n+1)) (s : Tail)
    (ρ : Val A (context (ctx n))) (z : Stack A s) (c : Choice) :
    run (binaryMeaning A f) (emitFork p b s c) (ρ,z) =
      (val f (Ordinary.localH user_active p b) ρ,z) := by
  rw [emitFork, run_append, Ordinary.value _ user_activeLaw]
  cases c with
  | inlineSeed =>
    rw [block, substCode, compileCode_correct, Term.eval_single (binaryMeaning A f) b p ρ]
    rfl
  | retainSeed =>
    rw [block]
    erw [run_append, run_retain, compileCode_correct]
    rfl
  | bindSeed => rw [block, compileCode_correct]; rfl

end Fork
