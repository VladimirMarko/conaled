import Examples.ExpressionLibrary
import SquareKit.Internal.CoreSyntax

/-! Independent specification of a two-level dependent selector. -/
namespace SelectionTrial
open SquareKit.Author (Number Valid checked evenOdd)
open SquareKit.Internal.CoreSyntax

inductive Side where
  | outer
  | inner

inductive Observation where
  | parity
  | value

structure Request where
  side : Side
  observation : Observation

def Request.source (r : Request) : String :=
  let input := match r.side with
    | .outer => "(checked x h)"
    | .inner => "(checked y k)"
  let body := match r.observation with
    | .parity => "(evenOdd " ++ input ++ ")"
    | .value => input
  "(use Number Valid Point checked evenOdd)\n" ++
  "(def pick ((x Number) (h (Valid x)))\n" ++
  "  (all ((y Number) (k (Valid y))) Number)\n" ++
  "  (fn ((y Number) (k (Valid y))) " ++ body ++ "))\n"

abbrev Selector := (x : Nat) → x < 4 → (y : Nat) → y < 4 → Nat

def Request.eval (r : Request) : Selector := fun x _ y _ =>
  let n := match r.side with
    | .outer => x
    | .inner => y
  match r.observation with
  | .parity => n % 2
  | .value => n

def Corresponds (source : String) (f : Selector) (r : Request) : Prop :=
  source = r.source ∧ ∀ x h y k, f x h y k = r.eval x h y k

def number : Expr := .const ``Number []
def valid : Expr := .app (.const ``Valid []) (.bvar 0)
def twice (bind : Expr → Expr → Expr) (body : Expr) : Expr :=
  bind number (bind valid (bind number (bind valid body)))

def statement : Expr := twice .all number

def selected (n : Nat) : Expr :=
  .app (.app (.const ``checked []) (.bvar (n + 1))) (.bvar n)

def Side.argument : Side → Expr
  | .outer => (selected 0).shift.shift
  | .inner => selected 0

theorem outer_argument : Side.outer.argument = selected 2 := rfl

def Side.parityBody (s : Side) : Expr :=
  twice .lam (.app (.const ``evenOdd []) s.argument)

theorem rebound : Side.outer.parityBody ≠ Side.inner.parityBody := by
  intro h
  simp [Side.parityBody, twice, Side.argument, selected,
    Expr.shift, Expr.rename] at h

def recognize (src : String) : Option Request :=
  [Request.mk .outer .parity, ⟨.inner,.parity⟩, ⟨.outer,.value⟩, ⟨.inner,.value⟩].find?
    (fun r => src == r.source)

theorem recognized {src : String} {r : Request} (h : recognize src = some r) : src = r.source := by
  unfold recognize at h
  have ok := List.find?_some h
  exact eq_of_beq ok

theorem complete (r : Request) : recognize r.source = some r := by
  rcases r with ⟨s,o⟩
  cases s <;> cases o <;> rfl

theorem Corresponds.realizes {src : String} {f : Selector} {r : Request}
    (h : Corresponds src f r) :
    recognize src = some r ∧ ∀ x hx y hy, f x hx y hy = r.eval x hx y hy :=
  ⟨h.1.symm ▸ complete r, h.2⟩

/-- At (2,3) the two parity results and the two raw values are all distinct. -/
def probe (f : Selector) : Nat := f 2 (by decide) 3 (by decide)

theorem distinguish (r s : Request) : probe r.eval = probe s.eval ↔ r = s := by
  rcases r with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [probe, Request.eval]

/-- The observation suffices only after establishing membership in the family. -/
theorem identifies {f : Selector} {r : Request} (member : ∃ s : Request, f = s.eval)
    (test : probe f = probe r.eval) : f = r.eval := by
  obtain ⟨s,rfl⟩ := member
  exact congrArg Request.eval ((distinguish s r).mp test)

end SelectionTrial
