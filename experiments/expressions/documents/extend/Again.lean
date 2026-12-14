import ProgramChecks

/-! Extend a second time. Swapping the two output fields is already definable via splice. -/
namespace EditExtension
open DocumentEdit Field SquareKit.GuardedTheory
open SquareKit.GuardedTheory.OperationRelation

def extra : Signature := ⟨Unit,fun _ => 1,Empty,Empty.elim⟩
abbrev twice := full.sum extra
abbrev Further := Term twice Empty

variable {A B : Type}

def swaps (s : A → Bool → A) : Algebra twice where
  Carrier := Arr A
  operation
    | .inl o, xs => (actions s).operation o xs
    | .inr _, xs => Prod.swap ∘ xs (0 : Fin 1)
  Predicate
    | .inl o => (actions s).Predicate o
    | .inr p => nomatch p

def swapAfter (p : Further) : Further := .app (.inr ()) (fun _ => p)
def runTwice (s : A → Bool → A) (p : Further) := p.eval (swaps s) Empty.elim

theorem before (s : A → Bool → A) (p : Program) :
    runTwice s (p.inl extra) = eval s p :=
  Term.eval_inl (swaps s) p Empty.elim

theorem again {s : A → Bool → A} {t : B → Bool → B}
    (f : A → B) (h : ∀ a b, f (s a b) = t (f a) b) :
    Closed (swaps s) (swaps t) (Related f) := by
  apply (closed_sum (S := full) (T := extra) (M := swaps s) (N := swaps t) (Related f)).mpr
  refine ⟨extended f h,?_⟩
  intro _ x y r a
  exact congrArg Prod.swap (r (0 : Fin 1) a)

theorem replace_swap (s : A → Bool → A) (p : Program) :
    runTwice s (swapAfter (p.inl extra)) =
      eval s (sequence p (splice (inc (.copy body)) (inc (.copy heading)))) :=
  congrArg (fun f : Arr A => Prod.swap ∘ f) (before s p)

example (d : Document) :
    runTwice snoc (swapAfter (cutover.inl extra)) d = (d.1 ++ [true],d.1) := rfl

end EditExtension
