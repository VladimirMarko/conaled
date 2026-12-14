import Examples.TheoryRelations

/-! File-level comparisons with model-specific finite carriers and bounds.
Resolve both edges against the same named middle model. -/
namespace SquareKit.FiniteTheory.Comparison

private structure Edge where
  left : String
  right : String
  cells : Grid

private structure File (σ : Vocabulary) where
  models : Entries Site := []
  routes : Entries (Edge × Option Edge) := []
  programs : Entries (Program σ) := []

variable {σ : Vocabulary}

private def direct (book : File σ) (name : String) : Except String Edge := do
  let (a, none) ← fetch book.routes name | throw "via needs two direct edges"
  return a

private def add (book : File σ) : Row → List Row → Except String (File σ × List Row)
  | ["model", name, size], ("limit" :: bounds) :: rows => do
    let n + 1 ← number size | throw "empty carrier"
    let limits ← readLimits n bounds
    let (m, rest) ← readModel n σ rows
    let site := Site.mk name n limits m
    return ({book with models := ← FiniteTheory.insert book.models name site}, rest)
  | "relate" :: name :: left :: right :: entries, rows => do
    let L ← fetch book.models left
    let R ← fetch book.models right
    let cells ← vector ((L.n + 1) * (R.n + 1)) entries
    unless cells.all (· ≤ 1) do throw "expected relation entries 0 or 1"
    let route := (Edge.mk left right cells, none)
    return ({book with routes := ← FiniteTheory.insert book.routes name route}, rows)
  | ["via", name, first, second], rows => do
    let a ← direct book first
    let b ← direct book second
    unless a.right = b.left do throw "expected common middle model"
    return ({book with routes := ← FiniteTheory.insert book.routes name (a, some b)}, rows)
  | ["program", name], rows => do
    let (t, rest) ← readProgram σ rows
    return ({book with programs := ← FiniteTheory.insert book.programs name t}, rest)
  | row, _ => .error s!"unexpected declaration {row}"

private def declarations : Nat → File σ → List Row → Except String (File σ)
  | _, book, [] => .ok book
  | fuel + 1, book, row :: rows => do
    let (next, rest) ← add book row rows
    declarations fuel next rest
  | 0, _, _ => .error "too many declarations"

structure Query where
  vocabulary : Vocabulary
  left : Site
  right : Site
  path : Path left right
  term : Program vocabulary
  x : Value left.n
  v : Value left.n
  y : Value right.n
  w : Value right.n

structure Sample where
  x : Nat
  v : Nat
  y : Nat
  w : Nat

def requestRows (rs : List Row) (route program : String) (s : Sample) : Except String Query := do
  let (ops, ["models"] :: rest) ← readOps [] rs | throw "expected models"
  let book ← declarations (σ := ops) rest.length {} rest
  let (a, tail) ← fetch book.routes route
  let t ← fetch book.programs program
  let L ← fetch book.models a.left
  let x ← value L.n s.x
  let v ← value L.n s.v
  let M ← fetch book.models a.right
  match tail with
  | none =>
    return ⟨ops, L, M, .direct a.cells, t, x, v, ← value M.n s.y, ← value M.n s.w⟩
  | some b =>
    let R ← fetch book.models b.right
    return ⟨ops, L, R, .through M a.cells b.cells, t, x, v, ← value R.n s.y, ← value R.n s.w⟩

def request (src route program : String) (s : Sample) : Except String Query :=
  requestRows (rows src) route program s

end SquareKit.FiniteTheory.Comparison
