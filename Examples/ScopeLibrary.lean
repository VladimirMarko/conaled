import Examples.AssignmentLibrary
import Examples.BindingLibrary
import Examples.WordLibrary

/-! Compare two folds under binders. Interpret the existing binary code
on any small carrier with a supplied operation. -/
namespace SquareKit.Author
open FirstOrderCompiler

def binarySig := declare (named 0 twoInputs) emptySig
theorem declared : Declared (named 0 twoInputs) binarySig := List.Mem.head _

abbrev BinaryCode := Body binarySig twoInputs

def binaryMeaning (A : Type) (f : A → A → A) :
    {a b : Ty} → FiniteTheory.Op binarySig a b → Val A a → Val A b
  | _, _, .call s h, x => by
    have e : s = named 0 twoInputs := List.mem_singleton.mp h
    subst s
    exact f x.1 x.2

def binaryValue (A : Type) (f : A → A → A) (c : BinaryCode) (x y : A) : A :=
  eval (binaryMeaning A f) c ((),x,y)

def binaryRun (A : Type) (f : A → A → A) (s : Tail)
    (c : BinaryCode) (x y : A) (z : StackMachine.Stack A s) :=
  StackMachine.run (binaryMeaning A f)
    ((compile (StackMachine.target _ (binaryMeaning A f)) c).code s) (((),x,y),z)

theorem executes (A : Type) (f : A → A → A) (s : Tail) (c : BinaryCode)
    (x y : A) (z : StackMachine.Stack A s) :
    binaryRun A f s c x y z = (binaryValue A f c x y,z) :=
  StackMachine.compile_correct (binaryMeaning A f) c s ((),x,y) z

/-- Each scoped child must preserve the relation for all related
assignments to its own fresh slots. -/
def RelatedInputs (S : Binding) (A B : Type) (R : A → B → Prop)
    (s : S.Symbol) (p : Inputs S A s) (q : Inputs S B s) : Prop :=
  ∀ i x y, (∀ j, R (x j) (y j)) → R (p i x) (q i y)

def Compatible (S : Binding) (A B : Type) (R : A → B → Prop)
    (a : ActionOn S A) (b : ActionOn S B) (s : S.Symbol) : Prop :=
  ∀ p q, RelatedInputs S A B R s p q → R (a s p) (b s q)

theorem transfer (S : Binding) (A B : Type) (R : A → B → Prop)
    (a : ActionOn S A) (b : ActionOn S B) (ops : ∀ s, Compatible S A B R a b s)
    (V : Type) (u : V → A) (v : V → B) (inputs : ∀ i, R (u i) (v i)) (t : Raw S V) :
    R (meaningOf S A a V u t) (meaningOf S B b V v t) := by
  induction t with
  | var x => exact inputs x
  | app s xs ih =>
    unfold meaningOf
    rw [DependentPairJudgments.Contextual.Algebra.eval, DependentPairJudgments.Contextual.Algebra.eval]
    apply ops s
    intro i x y h
    apply ih i
    rintro (j|k)
    · exact h j
    · exact inputs k

end SquareKit.Author
