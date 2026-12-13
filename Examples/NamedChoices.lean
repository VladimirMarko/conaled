import Examples.GuardedChoices

/-! Named authoring for executable, finite dependent choices. -/
namespace SquareKit.NamedChoices
open FirstOrderCompiler FlagPacket GuardedChoices
variable {Γ : Ctx}

abbrev Env (Γ : Ctx) := List (String × Expr Γ)

def double (x : Expr Γ) : Expr Γ := .prim (.old .twice) x

def numeral (k : Nat) : Expr Γ :=
  (Nat.toDigits 2 k).foldl (fun x c => if c == '1' then inc (double x) else double x) zero

/-- Read the same tokens during kernel replay. Traversing characters
avoids relying on reduction of optimized string iterators. -/
def natural (s : String) : Option Nat :=
  if s.isEmpty then none else
    s.toList.foldlM (fun n c =>
      if c.isDigit then some (10 * n + (c.toNat - '0'.toNat)) else none) 0

def parts (s : String) : List String :=
  (s.toList.splitOn ':').map String.ofList

def atom (env : Env Γ) (pos : Nat) (s : String) : Except String (Expr Γ) :=
  match natural s with
  | some k => .ok (numeral k)
  | none => match env.lookup s with
    | some x => .ok x
    | none => .error s!"token {pos}: unknown name {s}"

def expression (env : Env Γ) (pos : Nat) (s : String) : Except String (Expr Γ) := do
  let read := atom env pos
  match parts s with
  | [x] => read x
  | ["succ", x] => return inc (← read x)
  | ["double", x] => return double (← read x)
  | ["mux", f, lo, hi] => return mux (← read f) (← read lo) (← read hi)
  | _ => throw s!"token {pos}: malformed expression"

inductive Program : Ctx → Type where
  | bind {Γ : Ctx} (value : Expr Γ) (rest : Program (.base :: Γ)) : Program Γ
  | take {Γ : Ctx} (pos : Nat) (name : String) (bound value : Expr Γ) (rest : Program (.base :: Γ)) : Program Γ
  | result {Γ : Ctx} (pos : Nat) (bound value : Expr Γ) : Program Γ

abbrev Source := Nat × Program [.base]

def extend (env : Env Γ) (name : String) : Env (.base :: Γ) :=
  (name, newest) :: env.map (fun (key, x) => (key, Term.rename (fun v => .there v) x))

def checkName (pos : Nat) (s : String) : Except String Unit :=
  match s.toList with
  | c :: cs =>
    if c.isAlpha && cs.all (fun x => x.isAlphanum || x == '_') then .ok ()
    else .error s!"token {pos}: expected identifier"
  | [] => .error s!"token {pos}: expected identifier"

def parseBody {Γ : Ctx} (env : Env Γ) (pos : Nat) : List String → Except String (Program Γ)
  | ["return", size, term] => do
    return .result (pos+2) (← expression env (pos+1) size) (← expression env (pos+2) term)
  | "let" :: name :: term :: rest => do
    checkName (pos+1) name
    let v ← expression env (pos+2) term
    return .bind v (← parseBody (extend env name) (pos+3) rest)
  | "take" :: name :: size :: term :: rest => do
    checkName (pos+1) name
    let b ← expression env (pos+2) size
    let v ← expression env (pos+3) term
    return .take (pos+3) name b v (← parseBody (extend env name) (pos+4) rest)
  | ["take", _, _] => .error s!"token {pos+3}: missing value"
  | ["let", _] | ["return", _] => .error s!"token {pos+2}: missing value"
  | _ => .error s!"token {pos}: expected let NAME TERM, take NAME BOUND VALUE or return BOUND VALUE"

def parse : List String → Except String Source
  | "input" :: name :: value :: rest => do
    checkName 2 name
    let some k := natural value | throw "token 3: expected natural input"
    return (k, ← parseBody [(name, newest)] 4 rest)
  | _ => .error "token 1: expected input NAME NAT"

def machine (e : Expr Γ) (ρ : Val Nat (context Γ)) : Nat :=
  (StackMachine.run interpret ((compile (StackMachine.target Prim interpret) e).code [])
    (ρ, ())).1

abbrev Answer := List (String × Nat × Nat) × Nat × Nat

abbrev Evaluator := {G : Ctx} → Expr G → Val Nat (context G) → Nat

def run (read : Evaluator) : {G : Ctx} → Program G → Val Nat (context G) → Except String Answer
  | _, .result pos bound value, ρ =>
    let k := read bound ρ
    let v := read value ρ
    if v < k then .ok ([], k, v) else .error s!"token {pos}: {v} outside Fin {k}"
  | _, .bind value rest, ρ => run read rest (ρ, read value ρ)
  | _, .take pos name bound value rest, ρ => do
    let k := read bound ρ
    let v := read value ρ
    if v < k then
      let (slots, last) ← run read rest (ρ, v)
      return ((name, k, v) :: slots, last)
    else throw s!"token {pos}: {name} = {v} outside Fin {k}"

def execute (tokens : List String) : Except String Answer := do
  let (k, p) ← parse tokens
  run machine p ((), k)

def direct (tokens : List String) : Except String Answer := do
  let (k, p) ← parse tokens
  run (eval interpret) p ((), k)

theorem machine_eq : @Eq Evaluator machine (eval interpret) := by
  funext G e ρ
  exact congrArg Prod.fst (StackMachine.compile_correct interpret e [] ρ ())

theorem replay (tokens : List String) : execute tokens = direct tokens := by
  unfold execute
  rw [machine_eq]
  rfl

open Display (Point)

def enter {D : Display Prim Γ} (x : Point interpret D) (bound value : Expr Γ)
    (h : eval interpret value x.val < eval interpret bound x.val) :
    Point interpret (D.extend bound) := ⟨(x.val, eval interpret value x.val), x.property, h⟩

/-- A derivation of a legal trace. Each take extends the current display.
A let computes a prescribed value and hence inhabits its successor bound. -/
inductive Judgment : {G : Ctx} → {D : Display Prim G} →
    Point interpret D → Program G → Answer → Prop where
  | result {G : Ctx} {D : Display Prim G} {x : Point interpret D} {pos : Nat}
      {bound value : Expr G} (h : eval interpret value x.val < eval interpret bound x.val) :
      Judgment x (.result pos bound value) ([], eval interpret bound x.val, eval interpret value x.val)
  | bind {G : Ctx} {D : Display Prim G} {x : Point interpret D} {value : Expr G}
      {rest : Program (.base :: G)} {out : Answer}
      (next : Judgment (enter x (inc value) value (Nat.lt_succ_self _)) rest out) :
      Judgment x (.bind value rest) out
  | take {G : Ctx} {D : Display Prim G} {x : Point interpret D} {pos : Nat} {name : String}
      {bound value : Expr G} {rest : Program (.base :: G)} {slots last}
      (h : eval interpret value x.val < eval interpret bound x.val)
      (next : Judgment (enter x bound value h) rest (slots, last)) :
      Judgment x (.take pos name bound value rest)
        ((name, eval interpret bound x.val, eval interpret value x.val) :: slots, last)

variable {D : Display Prim Γ} {x : Point interpret D} {p : Program Γ} {out : Answer}

theorem Judgment.complete (d : Judgment x p out) :
    run (eval interpret) p x.val = .ok out := by
  induction d with
  | result h => rw [run, ite_eq_left h]
  | bind _ ih => exact ih
  | take h _ ih =>
    simp only [run, h, ite_true]
    unfold enter at ih
    dsimp only at ih
    rw [ih]
    rfl

theorem sound (x : Point interpret D) (p : Program Γ)
    (h : run (eval interpret) p x.val = .ok out) : Judgment x p out := by
  induction p generalizing out with
  | result pos bound value =>
    simp only [run] at h
    split at h
    · cases h
      exact .result ‹_›
    · contradiction
  | bind value rest ih =>
    exact .bind (ih (enter x (inc value) value (Nat.lt_succ_self _)) h)
  | take pos name bound value rest ih =>
    simp only [run] at h
    split at h
    · rename_i ok
      cases hr : run (eval interpret) rest (x.val, eval interpret value x.val) with
      | error e => rw [hr] at h; contradiction
      | ok result =>
        rcases result with ⟨slots, last⟩
        rw [hr] at h
        cases h
        exact .take ok (ih (enter x bound value ok) hr)
    · contradiction

def Admitted (tokens : List String) (answer : Answer) : Prop :=
  ∃ k p, parse tokens = .ok (k, p) ∧
    Judgment (D := base) ⟨((), k), trivial⟩ p answer

theorem admission {tokens : List String} :
    execute tokens = .ok out ↔ Admitted tokens out := by
  rw [replay]
  unfold direct
  constructor
  · intro h
    cases hp : parse tokens with
    | error e => rw [hp] at h; contradiction
    | ok source =>
      rcases source with ⟨k, p⟩
      rw [hp] at h
      exact ⟨k, p, hp, sound _ p h⟩
  · rintro ⟨k, p, hp, d⟩
    rw [hp]
    exact d.complete

theorem Judgment.selected {slots : List (String × Nat × Nat)} {k v : Nat}
    (d : Judgment x p (slots, k, v)) : v < k := by
  generalize he : (slots, k, v) = ans at d
  induction d generalizing slots with
  | result h => cases he; exact h
  | bind _ ih => exact ih he
  | take _ _ ih => cases he; exact ih rfl

/-- Extract the selected finite element directly from the replayed evidence. -/
def selection {tokens : List String} {slots : List (String × Nat × Nat)} {k v : Nat}
    (h : execute tokens = .ok (slots, k, v)) : Fin k :=
  ⟨v, by
    obtain ⟨_, _, _, d⟩ := admission.mp h
    exact d.selected⟩

example : execute ["input", "n", "2", "take", "x", "y", "1", "let", "y", "2",
    "return", "n", "x"] = .error "token 6: unknown name y" := by rw [replay]; rfl

example : execute ["input", "n", "2", "return", "n", "x"] =
    .error "token 6: unknown name x" := by rw [replay]; rfl

example : execute ["input", "n", "2", "take", "x", "0", "0", "return", "n", "1"] =
    .error "token 7: x = 0 outside Fin 0" := by rw [replay]; rfl

example : execute ["input", "n", "2", "return", "n", "n"] =
    .error "token 6: 2 outside Fin 2" := by rw [replay]; rfl

theorem independent : Admitted ["input", "n", "2", "let", "k", "double:n", "take", "x",
    "succ:k", "1", "return", "succ:k", "x"] ([("x", 5, 1)], 5, 1) := by
  apply admission.mp
  rw [replay]
  rfl

example : (selection (admission.mpr independent)).val = 1 := rfl

/-- Compute the first choice, then reuse it in both arguments of the second.
Decreasing only the initial input invalidates the first choice. -/
def computed (input : String) : List String :=
  ["input", "n", input, "take", "x", "n", "succ:0", "take", "y", "succ:x", "x",
    "return", "2", "y"]

example : Admitted (computed "2") ([("x", 2, 1), ("y", 2, 1)], 2, 1) := by
  apply admission.mp
  rw [replay]
  rfl

example : execute (computed "1") = .error "token 7: x = 1 outside Fin 1" := by
  rw [replay]
  rfl

end SquareKit.NamedChoices
