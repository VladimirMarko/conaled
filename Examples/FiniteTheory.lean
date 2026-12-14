import SquareKit.FirstOrderComparison
import Applications.Stack.Machine
import SquareKit.FirstOrderContext

/-! A finite, one-sorted signature. Each operation has a product of zero,
one or two arguments. Models assign tables independently of programs. -/
namespace SquareKit.FiniteTheory
open FirstOrderCompiler

inductive Arity where
  | nullary | unary | binary
  deriving DecidableEq

def Arity.input : Arity → Ty
  | .nullary => .unit
  | .unary => .base
  | .binary => .prod .base .base

def Arity.width (size : Nat) : Arity → Nat
  | .nullary => 1
  | .unary => size
  | .binary => size * size

structure Symbol where
  name : String
  arity : Arity
  deriving DecidableEq

abbrev Vocabulary := List Symbol

inductive Op (σ : Vocabulary) : Ty → Ty → Type where
  | call (s : Symbol) (member : s ∈ σ) : Op σ s.arity.input .base

abbrev Value (n : Nat) := Fin (n + 1)
abbrev Model (n : Nat) := List (String × List (Value n))
abbrev Inputs : Ctx := [.base, .base]
abbrev Expr (σ : Vocabulary) (Γ : Ctx) := Term (Op σ) Γ .base
abbrev Program (σ : Vocabulary) := Expr σ Inputs

variable {n : Nat} {σ : Vocabulary}

def column : (a : Arity) → Val (Value n) a.input → Nat
  | .nullary, _ => 0
  | .unary, x => x.val
  | .binary, (x, y) => x.val * (n + 1) + y.val

/-- The file reader requires an exact row for each declared operation.
The total extension here also permits arbitrary sparse tables in Lean. -/
def applyTable (M : Model n) (s : Symbol) (x : Val (Value n) s.arity.input) : Value n :=
  ((M.lookup s.name).getD [])[column (n := n) s.arity x]?.getD 0

def meaning (M : Model n) :
    {a b : Ty} → Op σ a b → Val (Value n) a → Val (Value n) b
  | _, _, .call s _, x => applyTable M s x

def run (M : Model n) (t : Program σ) (x v : Value n) : Value n :=
  (StackMachine.run (meaning M)
    ((compile (StackMachine.target (Op σ) (meaning M)) t).code [])
    ((((), x), v), ())).1

theorem run_eq (M : Model n) (t : Program σ) (x v : Value n) :
    run M t x v = eval (meaning M) t (((), x), v) :=
  congrArg Prod.fst (StackMachine.compile_correct (meaning M) t [] (((), x), v) ())

def substitute (t a b : Program σ) : Program σ :=
  Term.subst (Term.Sub.pair (Term.Sub.pair Term.Sub.terminal a) b) t

theorem run_substitute (M : Model n) (t a b : Program σ) (x v : Value n) :
    run M (substitute t a b) x v = run M t (run M a x v) (run M b x v) := by
  simp only [run_eq, substitute, Term.Sub.eval_substitution, Term.Sub.pull_pair]

abbrev View (n : Nat) := Value n → Nat

def view (labels : List Nat) : View n := fun x => labels[x.val]?.getD 0

def representation (o : View n) : Relational.RelRep :=
  ⟨Value n, Value n, fun x y => o x = o y⟩

/-- Test the two tables at *related* arguments, even when their
representatives differ. The binary inputs are related componentwise. -/
def Law (o : View n) (L R : Model n) (s : Symbol) : Prop :=
  ∀ x y, FirstOrderRelations.Related (representation o) s.arity.input x y →
    o (applyTable L s x) = o (applyTable R s y)

instance (o : View n) (L R : Model n) (s : Symbol) : Decidable (Law o L R s) := by
  rcases s with ⟨name, a⟩
  cases a with
  | nullary =>
    exact decidable_of_iff
      (o (applyTable L ⟨name, .nullary⟩ ()) = o (applyTable R ⟨name, .nullary⟩ ()))
      ⟨fun h _ _ _ => h, fun h => h () () trivial⟩
  | unary =>
    exact inferInstanceAs (Decidable (∀ x y : Value n, o x = o y →
      o (applyTable L ⟨name, .unary⟩ x) = o (applyTable R ⟨name, .unary⟩ y)))
  | binary =>
    exact decidable_of_iff
      (∀ a b c d : Value n, o a = o c → o b = o d →
        o (applyTable L ⟨name, .binary⟩ (a, b)) = o (applyTable R ⟨name, .binary⟩ (c, d)))
      ⟨fun h x y e => h x.1 x.2 y.1 y.2 e.1 e.2, fun h a b c d i j => h (a,b) (c,d) ⟨i,j⟩⟩

def Laws (σ : Vocabulary) (o : View n) (L R : Model n) : Prop :=
  ∀ s ∈ σ, Law o L R s

instance (σ : Vocabulary) (o : View n) (L R : Model n) : Decidable (Laws σ o L R) := by
  unfold Laws
  infer_instance

/-- Open-term comparison at the observed sort. -/
def Preserves (σ : Vocabulary) (o : View n) (L R : Model n) : Prop :=
  ∀ (t : Program σ) (x v y w : Value n), o x = o y → o v = o w →
    o (run L t x v) = o (run R t y w)

variable {o : View n} {L R M : Model n}

theorem Laws.preserves (h : Laws σ o L R) : Preserves σ o L R := by
  have localLaw : FirstOrderRelations.Compatible (representation o)
      (meaning (σ := σ) L) (meaning R) := by
    intro a b p x y hxy
    cases p with
    | call s mem => exact h s mem x y hxy
  intro t x v y w hx hv
  rw [run_eq, run_eq]
  exact FirstOrderRelations.eval_related _ _ _ localLaw t
    (x := (((), x), v)) (y := (((), y), w)) ⟨⟨trivial, hx⟩, hv⟩

theorem Preserves.trans (f : Preserves σ o L M) (g : Preserves σ o M R) :
    Preserves σ o L R := by
  intro t x v y w hx hv
  exact (f t x v x v rfl rfl).trans (g t x v y w hx hv)

end SquareKit.FiniteTheory
