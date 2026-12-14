import Examples.FiniteTheory
import Examples.NamedChoices

/-! File syntax for finite theory experiments. A program always starts in
the context of two independent inputs named x and v. -/
namespace SquareKit.FiniteTheory
open FirstOrderCompiler

abbrev Row := List String
abbrev Entries (α : Type) := List (String × α)

structure Route where
  observation : String
  start : String
  middle : List String
  finish : String

structure Change (σ : Vocabulary) where
  state : Program σ
  pick : Program σ

structure Book (n : Nat) (σ : Vocabulary) where
  limits : List Nat
  models : Entries (Model n) := []
  views : Entries (List Nat) := []
  routes : Entries Route := []
  programs : Entries (Program σ) := []
  changes : Entries (Change σ) := []

variable {n : Nat} {σ : Vocabulary} {Γ : Ctx} {α : Type}

def fetch (table : Entries α) (key : String) : Except String α :=
  match table.lookup key with
  | none => .error s!"unknown name {key}"
  | some value => .ok value

def insert (table : Entries α) (key : String) (value : α) : Except String (Entries α) := do
  NamedChoices.checkName 2 key
  if (table.lookup key).isSome then throw s!"duplicate name {key}"
  return (key, value) :: table

def number (s : String) : Except String Nat :=
  match NamedChoices.natural s with
  | some k => .ok k
  | none => .error s!"expected natural number, got {s}"

def vector (size : Nat) (row : Row) : Except String (List Nat) := do
  unless row.length = size do throw s!"expected {size} entries, got {row.length}"
  row.mapM number

def Book.limit (book : Book n σ) (x : Value n) := book.limits[x.val]?.getD 0

def value (n k : Nat) : Except String (Value n) :=
  if h : k < n + 1 then .ok ⟨k, h⟩ else .error s!"{k} outside carrier of size {n+1}"

def readModel (n : Nat) : Vocabulary → List Row → Except String (Model n × List Row)
  | [], rows => .ok ([], rows)
  | op :: ops, (name :: entries) :: rows => do
    unless name = op.name do throw s!"expected table for {op.name}, got {name}"
    let values ← vector (op.arity.width (n + 1)) entries
    let row ← values.mapM (value n)
    let (more, rest) ← readModel n ops rows
    return ((name, row) :: more, rest)
  | op :: _, _ => .error s!"missing table for {op.name}"

private def arguments (env : Entries (Expr σ Γ)) (name : String) :
    (a : Arity) → List String → Except String (Term (Op σ) Γ a.input)
  | .nullary, [] => pure .unit
  | .unary, [x] => fetch env x
  | .binary, [x, y] => do return .pair (← fetch env x) (← fetch env y)
  | _, _ => throw s!"wrong arity for {name}"

private def expression (env : Entries (Expr σ Γ)) (word : String) : Except String (Expr σ Γ) := do
  let name :: args := NamedChoices.parts word | throw "empty expression"
  if args.isEmpty then
    if let some e := env.lookup name then return e
  let some s := σ.attach.find? (fun t => t.val.name == name)
    | throw s!"unknown operation or variable {name}"
  let op := Op.call s.val s.property
  return .prim op (← arguments env name s.val.arity args)

/-- Read a body over exactly the supplied lexical environment. -/
def readBody {Γ : Ctx} (env : Entries (Expr σ Γ)) :
    List Row → Except String (Expr σ Γ × List Row)
  | ["let", name, word] :: rest => do
    NamedChoices.checkName 2 name
    let rhs ← expression env word
    let next : Entries (Expr σ (.base :: Γ)) :=
      (name, .var .here) :: env.map fun (k, e) => (k, Term.rename (fun v => .there v) e)
    let (t, rows) ← readBody next rest
    return (.letE rhs t, rows)
  | ["return", word] :: rest => do return (← expression env word, rest)
  | _ => .error "expected let NAME EXPR or return EXPR"

private def inputs : Entries (Program σ) :=
  [("x", .var (.there .here)), ("v", .var .here)]

def readProgram (σ : Vocabulary) (rows : List Row) : Except String (Program σ × List Row) :=
  readBody inputs rows

def readLimits (n : Nat) (bounds : Row) : Except String (List Nat) := do
  let limits ← vector (n+1) bounds
  unless limits.all (· ≤ n + 1) do throw "limit larger than carrier"
  return limits

private def add (book : Book n σ) : Row → List Row → Except String (Book n σ × List Row)
  | ["model", name], rows => do
    let (m, rest) ← readModel n σ rows
    return ({book with models := ← insert book.models name m}, rest)
  | "observe" :: name :: entries, rows => do
    let view ← vector (n+1) entries
    return ({book with views := ← insert book.views name view}, rows)
  | ["compare", name, left, right, obs], rows => do
    let _ ← fetch book.models left
    let _ ← fetch book.models right
    let _ ← fetch book.views obs
    let route := Route.mk obs left [] right
    return ({book with routes := ← insert book.routes name route}, rows)
  | ["via", name, fst, snd], rows => do
    let a ← fetch book.routes fst
    let b ← fetch book.routes snd
    unless a.finish = b.start && a.observation = b.observation do
      throw "expected common middle model and observation"
    let route := Route.mk a.observation a.start (a.middle ++ a.finish :: b.middle) b.finish
    return ({book with routes := ← insert book.routes name route}, rows)
  | ["program", name], rows => do
    let (t, rest) ← readProgram σ rows
    return ({book with programs := ← insert book.programs name t}, rest)
  | ["subst", name, orig, x, v], rows => do
    let t ← fetch book.programs orig
    let s : Change σ := ⟨← expression inputs x, ← expression inputs v⟩
    let p := substitute t s.state s.pick
    return ({book with
      programs := ← insert book.programs name p
      changes := (name, s) :: book.changes}, rows)
  | row, _ => .error s!"unexpected declaration {row}"

/-- Each declaration consumes at least one row. -/
private def declarations : Nat → Book n σ → List Row → Except String (Book n σ)
  | _, book, [] => .ok book
  | fuel + 1, book, row :: rows => do
    let (next, rest) ← add book row rows
    declarations fuel next rest
  | 0, _, _ => .error "too many declarations"

def readOps (ops : Vocabulary) : List Row → Except String (Vocabulary × List Row)
  | ["op", name, arity] :: rest => do
    NamedChoices.checkName 2 name
    if ops.any (fun s => s.name == name) then throw s!"duplicate operation {name}"
    let a ← match arity with
      | "0" => pure Arity.nullary
      | "1" => pure Arity.unary
      | "2" => pure Arity.binary
      | _ => throw "expected arity 0, 1 or 2"
    readOps (⟨name, a⟩ :: ops) rest
  | rows => .ok (ops.reverse, rows)

def rows (src : String) : List Row :=
  ((src.toList.splitOn '\n').map fun line =>
    ((line.splitOn ' ').filter (· != [])).map String.ofList).filter (· != [])

def parseRows (rs : List Row) : Except String (Σ n σ, Book n σ) := do
  let ["size", size] :: rest := rs | throw "expected size N"
  let n + 1 ← number size | throw "empty carrier"
  let (σ, ("limit" :: bounds) :: rest) ← readOps [] rest
    | throw "expected op NAME ARITY or limit BOUNDS"
  let limits ← readLimits n bounds
  return ⟨n, σ, ← declarations rest.length {limits} rest⟩

def parse (src : String) : Except String (Σ n σ, Book n σ) :=
  parseRows (rows src)

end SquareKit.FiniteTheory
