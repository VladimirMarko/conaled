import SquareKit.RelationComposition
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

abbrev Link (n m : Nat) := Value n → Value m → Prop

namespace Link
variable {m k : Nat}

def representation (r : Link n m) : Relational.RelRep := ⟨Value n, Value m, r⟩

/-- The arity determines which related arguments to check, independently
of whether an operation comes from a table or an interpreted program. -/
def Respects (r : Link n m) (a : Arity)
    (f : Val (Value n) a.input → Value n) (g : Val (Value m) a.input → Value m) : Prop :=
  ∀ x y, FirstOrderRelations.Related (representation r) a.input x y → r (f x) (g y)

instance (r : Link n m) [d : DecidableRel r] (a : Arity)
    (f : Val (Value n) a.input → Value n) (g : Val (Value m) a.input → Value m) :
    Decidable (Respects r a f g) := by
  cases a with
  | nullary =>
    exact decidable_of_iff (r (f ()) (g ()))
      ⟨fun e _ _ _ => e, fun e => e () () trivial⟩
  | unary =>
    let test := fun (x : Value n) (y : Value m) => r (f x) (g y)
    letI : DecidableRel test := fun _ _ => d _ _
    exact inferInstanceAs (Decidable (∀ x y, r x y → test x y))
  | binary =>
    exact decidable_of_iff
      (∀ (a b : Value n) (x y : Value m), r a x → r b y → r (f (a,b)) (g (x,y)))
      ⟨fun e u v p => e u.1 u.2 v.1 v.2 p.1 p.2, fun e a b x y k l => e (a,b) (x,y) ⟨k,l⟩⟩

/-- Test each operation on related arguments. Binary inputs are
related componentwise, with potentially different carriers. -/
def Law (r : Link n m) (L : Model n) (R : Model m) (s : Symbol) : Prop :=
  ∀ x y, FirstOrderRelations.Related (representation r) s.arity.input x y →
    r (applyTable L s x) (applyTable R s y)

instance (r : Link n m) [d : DecidableRel r] (L : Model n) (R : Model m)
    (s : Symbol) : Decidable (Law r L R s) := by
  exact inferInstanceAs (Decidable (Respects r s.arity (applyTable L s) (applyTable R s)))

def Laws (σ : Vocabulary) (r : Link n m) (L : Model n) (R : Model m) : Prop :=
  ∀ s ∈ σ, Law r L R s

instance (σ : Vocabulary) (r : Link n m) [DecidableRel r] (L : Model n) (R : Model m) :
    Decidable (Laws σ r L R) := by
  unfold Laws
  infer_instance

def Preserves (σ : Vocabulary) (r : Link n m) (L : Model n) (R : Model m) : Prop :=
  ∀ (t : Program σ) x v y w, r x y → r v w → r (run L t x v) (run R t y w)

variable {r : Link n m} {L : Model n} {M : Model m}

theorem Laws.preserves (h : Laws σ r L M) : Preserves σ r L M := by
  have localLaw : FirstOrderRelations.Compatible (representation r)
      (meaning (σ := σ) L) (meaning M) := by
    intro a b p x y hxy
    cases p with
    | call s mem => exact h s mem x y hxy
  intro t x v y w hx hv
  rw [run_eq, run_eq]
  exact FirstOrderRelations.eval_related _ _ _ localLaw t
    (x := (((), x), v)) (y := (((), y), w)) ⟨⟨trivial, hx⟩, hv⟩

/-- A nullary symbol lets us produce related values even with no
related input. Conversely, testing its open term needs a related
pair to fill the two unused variables. -/
def HasConstantPair (σ : Vocabulary) (r : Link n m) : Prop :=
  ∀ name, ⟨name, .nullary⟩ ∈ σ → ∃ x y, r x y

/-- Testing all two-input programs recovers the local obligations for
arbitrary primitive meanings if the unused slots of constants can be filled. -/
theorem compatible_of_programs {f : {a b : Ty} → Op σ a b → Val (Value n) a → Val (Value n) b}
    {g : {a b : Ty} → Op σ a b → Val (Value m) a → Val (Value m) b}
    (h : ∀ (t : Program σ) x v y w, r x y → r v w →
      r (eval f t (((),x),v)) (eval g t (((),y),w))) (seed : HasConstantPair σ r) :
    FirstOrderRelations.Compatible (representation r) f g := by
  intro a b op x y e
  cases op with
  | call s mem =>
    rcases s with ⟨name,arity⟩
    cases arity with
    | nullary =>
      obtain ⟨u,v,d⟩ := seed name mem
      cases x
      cases y
      exact h (.prim (.call ⟨name,.nullary⟩ mem) .unit) u u v v d d
    | unary =>
      exact h (.prim (.call ⟨name,.unary⟩ mem) (.var .here)) x x y y e e
    | binary =>
      exact h (.prim (.call ⟨name,.binary⟩ mem)
        (.pair (.var (.there .here)) (.var .here))) x.1 x.2 y.1 y.2 e.1 e.2

theorem laws_iff : Laws σ r L M ↔ Preserves σ r L M ∧ HasConstantPair σ r := by
  constructor
  · intro h
    refine ⟨h.preserves, fun name mem => ?_⟩
    exact ⟨_, _, h ⟨name, .nullary⟩ mem () () trivial⟩
  rintro ⟨h, seed⟩
  simp only [Preserves, run_eq] at h
  exact fun s mem x y e =>
    compatible_of_programs (f := meaning L) (g := meaning M) h seed (.call s mem) e

def Preserves.square (h : Preserves σ r L M) (t : Program σ) :
    Relational.RelSquare (Relational.product (representation r) (representation r))
      (representation r) where
  impl x := run L t x.1 x.2
  spec y := run M t y.1 y.2
  preserves e := h t _ _ _ _ e.1 e.2

theorem Preserves.via {R : Model k} {s : Link m k}
    (h : Preserves σ r L M) (g : Preserves σ s M R) :
    Preserves σ (Relational.CompRel r s) L R := by
  rintro t x v z u ⟨y, a, b⟩ ⟨w, c, d⟩
  let pasted := Relational.existentialSquare (h.square t) (g.square t) (fun _ => rfl)
  exact pasted.preserves (r := (x, v)) (s := (z, u)) ⟨(y, w), ⟨a, c⟩, b, d⟩

end Link

def labelsAgree (o : View n) : Link n n := fun x y => o x = o y

instance (o : View n) : DecidableRel (labelsAgree o) :=
  fun x y => inferInstanceAs (Decidable (o x = o y))

def representation (o : View n) : Relational.RelRep := Link.representation (labelsAgree o)

abbrev Law (o : View n) (L R : Model n) (s : Symbol) := Link.Law (labelsAgree o) L R s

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

theorem Laws.preserves (h : Laws σ o L R) : Preserves σ o L R :=
  Link.Laws.preserves (r := labelsAgree o) h

theorem Preserves.trans (f : Preserves σ o L M) (g : Preserves σ o M R) :
    Preserves σ o L R := by
  intro t x v y w hx hv
  exact (f t x v x v rfl rfl).trans (g t x v y w hx hv)

end SquareKit.FiniteTheory
