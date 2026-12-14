import SquareKit.FirstOrderPaired
import Applications.Stack.PeriodicRows
import Applications.Stack.PrimitiveCalls

/-! Infer and recheck an optional sampler from primitive laws for paired executions. -/
namespace StackMachine.Sampling
open FirstOrderCompiler FirstOrderRelations Relational PeriodicRows
open FirstOrderCompiler.Traversal (Meaning)
variable {P : Ty → Ty → Type} {Γ : Ctx} {a b : Ty}

inductive Fact where
  | same
  | residue
  | unknown
  deriving DecidableEq, Repr

def Fact.Holds (d : Nat) : Fact → Nat → Nat → Prop
  | .same, x, y => x = y
  | .residue, x, y => x % (d+1) = y % (d+1)
  | .unknown, _, _ => True

/-- Relate a static observation to a pair of actual executions at period d+1. -/
def compareAt (d : Nat) : RelRep :=
  ⟨Fact, Nat × Nat, fun f z => f.Holds d z.1 z.2⟩

/-- A transfer function and its law for each primitive. Names are only for display. -/
structure Rules (op : Meaning P) (d : Nat) where
  step : {a b : Ty} → P a b → Val Fact a → Val Fact b
  valid : Compatible (compareAt d) step (pairedMeaning op op)
  name : {a b : Ty} → P a b → String

def fixed : (a : Ty) → Val Fact a
  | .base => .same
  | .unit => ()
  | .prod a b => (fixed a, fixed b)

theorem fixed_ok (d : Nat) (a : Ty) (x : Val Nat a) :
    Related (compareAt d) a (fixed a) (zipVal a x x) := by
  induction a with
  | base => rfl
  | unit => trivial
  | prod _ _ l r => exact ⟨l x.1, r x.2⟩

/-- Only the newest slot can differ, and it keeps the same residue. -/
def seed (Γ : Ctx) : Val Fact (context (.base :: .base :: Γ)) :=
  ((fixed (context Γ), .same), .residue)

variable {op : Meaning P} {d : Nat} (r : Rules op d)

theorem recover (c : Cell P Γ .base) (h : eval r.step c (seed Γ) = .same) :
    Periodic op c d := by
  intro ρ i j _
  have e : Related (compareAt d) (context (.base :: .base :: Γ))
      (seed Γ) (zipVal _ ((ρ, i), j % (d+1)) ((ρ, i), j)) :=
    ⟨⟨fixed_ok d _ ρ, rfl⟩, Nat.mod_mod _ _⟩
  have t := eval_related (compareAt d) r.step (pairedMeaning op op) r.valid c e
  erw [eval_zip op op c ((ρ, i), j % (d+1)) ((ρ, i), j), h] at t
  exact t

structure Event where
  rule : String
  inputs : List Fact
  outputs : List Fact
  deriving Repr, DecidableEq

def leaves : (a : Ty) → Val Fact a → List Fact
  | .base, x => [x]
  | .unit, _ => []
  | .prod a b, x => leaves a x.1 ++ leaves b x.2

/-- The log is in evaluation order and includes operations whose results are discarded. -/
def recording : Target P where
  Hom a b := Val Fact a → Val Fact b × List Event
  ident x := (x, [])
  terminal _ := ((), [])
  fst x := (x.1, [])
  snd x := (x.2, [])
  comp g f x :=
    let y := f x
    let z := g y.1
    (z.1, y.2 ++ z.2)
  pair f g x :=
    let y := f x
    let z := g x
    ((y.1, z.1), y.2 ++ z.2)
  primitive {a b} p x :=
    let y := r.step p x
    (y, [⟨r.name p, leaves a x, leaves b y⟩])

def recordingSound : Sound Fact (recording r) r.step where
  denote f x := (f x).1
  ident _ := rfl
  comp _ _ _ := rfl
  terminal _ := rfl
  fst _ := rfl
  snd _ := rfl
  pair _ _ _ := rfl
  primitive _ _ := rfl

open Resources.FoldCompiler (bodyCost)

theorem lookup_cost (v : Var Γ a) (x : Val Fact (context Γ)) :
    (compileVar (recording r) v x).2 = [] := by
  induction v with
  | here => rfl
  | there _ ih => exact ih x.1

theorem events (t : Term P Γ a) (x : Val Fact (context Γ)) :
    (compile (recording r) t x).2.length = bodyCost (fun _ => 1) t := by
  induction t with
  | var v => rw [compile, lookup_cost]; rfl
  | unit => rfl
  | pair t u l h =>
    simp only [compile, recording, bodyCost, List.length_append] at *
    rw [l, h]
  | letE t u l h =>
    simp only [compile, recording, bodyCost, List.length_append] at *
    rw [l, h, List.length_nil, Nat.zero_add]
  | fst t ih | snd t ih | prim _ t ih =>
    simp only [compile, recording, bodyCost, List.length_append] at *
    rw [ih]
    rfl

abbrev Report := Fact × List Event

def report (c : Cell P Γ .base) : Report := compile (recording r) c (seed Γ)

/-- Recompute from the current term and count primitive transfer calls, even on rejection. -/
def replay (c : Cell P Γ .base) (p : Report) : Bool × Nat :=
  let now := report r c
  (decide (now = p ∧ p.1 = .same), now.2.length)

def check (c : Cell P Γ .base) (p : Report) : Bool := (replay r c p).1

theorem dispatches (c : Cell P Γ .base) (p : Report) :
    (report r c).2.length = bodyCost (fun _ => 1) c ∧
    (replay r c p).2 = bodyCost (fun _ => 1) c :=
  ⟨events r c (seed Γ), events r c (seed Γ)⟩

theorem accepted (c : Cell P Γ .base) (p : Report) (h : check r c p) :
    Periodic op c d := by
  change decide (report r c = p ∧ p.1 = .same) = true at h
  obtain ⟨e, hp⟩ := of_decide_eq_true h
  apply recover r
  have h' : (report r c).1 = eval r.step c (seed Γ) :=
    compile_sound _ (recordingSound r) c (seed Γ)
  rw [← h', e, hp]

def validate (clip : P .base .base) (cap : ∀ n : Nat, op clip n = min n (d+1))
    (c : Cell P Γ .base) (p : Report) : Option (Sampler op c) :=
  if h : check r c p then some ⟨d, clip, cap, accepted r c p h⟩ else none

end StackMachine.Sampling
