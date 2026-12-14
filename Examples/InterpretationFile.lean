import SquareKit.FirstOrderInterpretation
import Examples.TheorySource

/-! One named program, two successive lists of images and a caller-selected model reader.
The only free names of each image are its formal parameters. -/
namespace SquareKit.FiniteTheory.Translation
open FirstOrderCompiler

abbrev MapOf (σ τ : Vocabulary) := Interpretation (Op σ) (Op τ)

variable {σ τ : Vocabulary}

def empty : MapOf [] τ
  | _, _, .call _ h => False.elim (List.not_mem_nil h)

def extend (s : Symbol) (image : Expr τ [s.arity.input]) (rest : MapOf σ τ) :
    MapOf (s :: σ) τ
  | _, _, .call t h =>
    if e : t = s then e.symm ▸ image
    else rest (.call t ((List.mem_cons.mp h).resolve_left e))

def parameters (τ : Vocabulary) : (a : Arity) → Row →
    Except String (Entries (Expr τ [a.input]))
  | .nullary, [] => pure []
  | .unary, [x] => pure [(x,.var .here)]
  | .binary, [x,y] => do
    if x == y then throw "duplicate parameter"
    return [(x,.fst (.var .here)),(y,.snd (.var .here))]
  | _, _ => throw "wrong parameter count"

structure Job where
  source : Vocabulary
  middle : Vocabulary
  target : Vocabulary
  name : String
  term : Program source
  first : MapOf source middle
  second : MapOf middle target
  n : Nat
  models : Entries (Model n)

def Job.translated (j : Job) : Program j.target :=
  Interpretation.translate (Interpretation.compose j.first j.second) j.term

def images (τ : Vocabulary) : (σ : Vocabulary) → List Row →
    Except String (MapOf σ τ × List Row)
  | [], rows => pure (empty, rows)
  | s :: σ, ("image" :: name :: args) :: rows => do
    unless name = s.name do throw s!"expected image {s.name}"
    for x in args do NamedChoices.checkName 2 x
    let env ← parameters τ s.arity args
    let (image, next) ← readBody env rows
    let (rest, finalRows) ← images τ σ next
    return (extend s image rest, finalRows)
  | s :: _, _ => throw s!"expected image {s.name}"

def readWith (tables : ∀ n, Vocabulary → List Row → Except String (Entries (Model n)))
    (rs : List Row) : Except String Job := do
  let (source, ["program", name] :: rest) ← readOps [] rs | throw "expected program"
  NamedChoices.checkName 2 name
  let (term, ["middle"] :: rest) ← readProgram source rest | throw "expected middle"
  let (middle, rest) ← readOps [] rest
  let (first, ["target"] :: rest) ← images middle source rest | throw "expected target"
  let (target, rest) ← readOps [] rest
  let (second, ["size", size] :: rest) ← images target middle rest | throw "expected size"
  let n + 1 ← number size | throw "empty carrier"
  return ⟨source, middle, target, name, term, first, second, n, ← tables n target rest⟩

def read : List Row → Except String Job := readWith fun n target rest => do
  let ["model", a] :: rest := rest | throw "expected first model"
  NamedChoices.checkName 2 a
  let (left, ["model", b] :: rest) ← readModel n target rest | throw "expected second model"
  let (right, []) ← readModel n target rest | throw "unexpected trailing rows"
  insert [(a,left)] b right

def readSingle : List Row → Except String Job := readWith fun n target rest => do
  let ["model", name] :: rest := rest | throw "expected model"
  NamedChoices.checkName 2 name
  let (model, []) ← readModel n target rest | throw "unexpected trailing rows"
  return [(name,model)]

end SquareKit.FiniteTheory.Translation
