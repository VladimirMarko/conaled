import Examples.TheoryReplay

open SquareKit.FiniteTheory

private def readNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some k => pure k
  | none => throw s!"expected natural number, got {s}"

private def failure {n : Nat} {σ : Vocabulary} (q : Query n σ) (m : Model n) :
    String := Id.run do
  for x in List.finRange (n + 1) do
    for v in List.finRange (n + 1) do
      if v.val < q.limit x then
        let r := run m q.term x v
        if q.limit x ≤ r.val then
          return s!"failed at {x.val} {v.val}, got {r.val} outside Fin {q.limit x}"
  return "failed"

private def report {n : Nat} {σ : Vocabulary} (q : Query n σ) :
    List String × Bool := Id.run do
  let mut lines := []
  let mut valid := true
  let mut left := q.source
  let mut name := q.route.start
  for right in q.middle ++ [q.target], next in q.route.middle ++ [q.route.finish] do
    for s in σ do
      let ok := decide (Law (view q.labels) left right s)
      let tag := if ok then "ok" else "failed"
      lines := s!"{name} -> {next}: {s.name} under {q.route.observation} {tag}" :: lines
      valid := valid && ok
    left := right
    name := next
  for m in [q.source, q.target], key in [q.route.start, q.route.finish] do
    let ok := decide (Closed q.limit m q.term)
    lines := s!"{key} result within limit {if ok then "ok" else failure q m}" :: lines
    valid := valid && ok
  return ("Laws on each edge. Result bounds at endpoints only." :: lines.reverse, valid)

private def compareAt {n : Nat} {σ : Vocabulary} (q : Query n σ)
    (x v : Value n) : Except String String := do
  unless v.val < q.limit x do throw s!"input {v.val} outside Fin {q.limit x}"
  let (lines, valid) := report q
  let left := run q.source q.term x v
  let right := run q.target q.term x v
  let rel := if view q.labels left = view q.labels right then "~" else "!~"
  let sample := s!"{q.route.start} {left.val} {rel} {q.route.finish} {right.val}"
  let status := fun (a : Value n) => if a.val < q.limit x then "legal" else "illegal"
  let legal := s!"{q.route.start} {status left}, {q.route.finish} {status right} in Fin {q.limit x}"
  let result := String.intercalate "\n" (lines ++ [sample, legal])
  if valid then return result else throw result

private def preamble (path src : String) : List String :=
  ["import Examples.TheoryReplay", "open SquareKit.FiniteTheory", "",
   s!"def source : String := {reprStr src}",
   s!"example : source = (include_str {reprStr path}) := rfl", ""]

private def emit {n : Nat} {σ : Vocabulary} (path src route program : String)
    (q : Query n σ) : Except String String := do
  let (lines, valid) := report q
  unless valid do throw (String.intercalate "\n" lines)
  let args := s!"source {reprStr route} {reprStr program}"
  return String.intercalate "\n" <| preamble path src ++
    lines.map ("-- " ++ ·) ++
    [s!"theorem verified : Certified {args} :=",
     s!"  certify {args} (by decide +kernel)"]

private def refuteSample {n : Nat} {σ : Vocabulary} (path src route program : String)
    (q : Query n σ) (x v : Value n) : Except String String := do
  let l := run q.source q.term x v
  let r := run q.target q.term x v
  unless v.val < q.limit x && l.val < q.limit x && r.val < q.limit x do
    throw "expected legal input and two legal results"
  if view q.labels l = view q.labels r then throw "observations agree at this input"
  let args := s!"source {reprStr route} {reprStr program}"
  return String.intercalate "\n" <| preamble path src ++
    [s!"theorem rejected : ¬ Certified {args} :=",
     s!"  refute_at {args} {x.val} {v.val} {l.val} {r.val} (by decide +kernel)"]

private def command (path src : String) (args : List String) : Except String String := do
  let ⟨n, _, book⟩ ← parse src
  match args with
  | ["run", model, program, x, v] =>
    let M ← fetch book.models model
    let t ← fetch book.programs program
    let state ← value n (← readNat x)
    let pick ← value n (← readNat v)
    let k := book.limit state
    unless pick.val < k do throw s!"input {pick.val} outside Fin {k}"
    let result := run M t state pick
    unless result.val < k do throw s!"result {result.val} outside Fin {k}"
    return s!"selected {result.val} : Fin {k}"
  | ["compare", route, program, x, v] =>
    compareAt (← resolve book route program) (← value n (← readNat x)) (← value n (← readNat v))
  | ["emit", route, program] =>
    emit path src route program (← resolve book route program)
  | ["refute", route, program, x, v] =>
    refuteSample path src route program (← resolve book route program)
      (← value n (← readNat x)) (← value n (← readNat v))
  | _ => throw "expected run MODEL PROGRAM X V, compare/refute ROUTE PROGRAM X V or emit ROUTE PROGRAM"

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | IO.eprintln "expected source file"; return 1
  let src ← IO.FS.readFile path
  let absolute ← IO.FS.realPath path
  match command absolute.toString src rest with
  | .ok text => IO.println text; return 0
  | .error msg => IO.eprintln msg; return 1
