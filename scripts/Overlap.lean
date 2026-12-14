import Examples.OverlapEdit
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Comparison
open SquareKit.FiniteTheory.Comparison.Overlap

private def validated (rs : List Row) (program : String) : Except String Expansion := do
  let d ← expand rs
  if d.blocks.isEmpty then throw "expected at least one groups declaration"
  for b in d.blocks do
    let q ← requestRows d.matrix b.name program ⟨0,0,0,0⟩
    unless b.Matches q do
      throw s!"{b.name}: expected {q.left.n+1} left and {q.right.n+1} right sets"
  return d

/-- Report extensional changes of declared edges only, in left-major order. -/
private def differences (a b : Expansion) : Except String String := do
  unless a.blocks.length = b.blocks.length do throw "different group declarations"
  let mut lines := #[]
  for x in a.blocks do
    let some y := b.blocks.find? (·.name == x.name) | throw s!"missing group {x.name}"
    unless x.left = y.left ∧ x.right = y.right ∧
        x.xs.length = y.xs.length ∧ x.ys.length = y.ys.length do
      throw s!"{x.name}: different endpoint or dimension"
    for (pair, k) in (x.groups.grid.zip y.groups.grid).zipIdx do
      if pair.1 != pair.2 then
        let sign := if pair.2 == 1 then "+" else "-"
        lines := lines.push s!"{x.name} {sign} {k / x.ys.length} {k % x.ys.length}"
  return String.intercalate "\n" lines.toList

private def expected : List String → Except String Claim
  | ["success",l,r] => do return .success (← number l) (← number r)
  | ["counter",l,r] => do return .counter (← number l) (← number r)
  | ["absent"] => return .absent
  | ["blocked"] => return .blocked
  | _ => throw "expected success L R, counter L R, absent or blocked"

private def render : Claim → String
  | .success l r => s!"(.success {l} {r})"
  | .counter l r => s!"(.counter {l} {r})"
  | .absent => ".absent"
  | .blocked => ".blocked"

private def result (q : Comparison.Query) (want : Option Claim) : Except String Claim := do
  if let some c := want then
    unless q.Checks c do throw s!"expected claim failed: {render c}"
    return c
  let l := q.first.val
  let r := q.second.val
  if q.Checks (.success l r) then return .success l r
  if q.Checks (.counter l r) then return .counter l r
  if q.Checks .absent then return .absent
  if q.Checks .blocked then return .blocked
  throw "no supported claim here, inspect the matrix with scripts/Relations.lean"

private def sources (srcPath path : String) (rs ms : List Row) : List String := [
    "open SquareKit.FiniteTheory SquareKit.FiniteTheory.Comparison.Overlap",
    s!"def src := include_str {reprStr srcPath}",
    s!"def matrix := include_str {reprStr path}",
    s!"def rs : List Row := {reprStr rs}",
    s!"def ms : List Row := {reprStr ms}"]

private def emit (srcPath path src matrix route program : String) (s : Sample)
    (want : Option Claim) :
    Except String String := do
  let rs := rows src
  let ms := rows matrix
  let d ← validated rs program
  unless ms = d.matrix do throw "matrix differs from the expansion"
  let claim ← result (← requestRows ms route program s) want
  let inputs := s!"⟨{s.x}, {s.v}, {s.y}, {s.w}⟩"
  return String.intercalate "\n" <|
    ["import Examples.OverlapSource"] ++ sources srcPath path rs ms ++ [
    s!"theorem replay : Certificate src matrix {reprStr route} {reprStr program} {inputs} {render claim} :=",
    "  certify (rs := rs) (ms := ms) (by decide +kernel) (by decide +kernel)",
    "    (by decide +kernel) (by decide +kernel)"]

private def readProof (text : String) :=
  s!"(Script.from_lines {reprStr (text.splitOn "\n")} (by decide +kernel) (by decide +kernel))"

private def witness (srcPath path src matrix route program : String) (o : Observation)
    (s : Sample) (claim : Claim) : Except String String := do
  let rs := rows src
  let ms := rows matrix
  let d ← patch rs o.name
  unless d.edit.Shows o do throw "incorrect reason, status or position"
  unless d.matrix = ms do throw "matrix differs from the edited expansion"
  unless d.Valid ms program o do throw "group resolution failed"
  let _ ← result (← requestRows ms route program s) (some claim)
  let tag := match o.status with
    | .allowed => ".allowed"
    | .suppressed => ".suppressed"
  let obs := s!"⟨{reprStr o.name}, {o.x}, {o.y}, {reprStr o.label}, {tag}⟩"
  let inputs := s!"⟨{s.x}, {s.v}, {s.y}, {s.w}⟩"
  return String.intercalate "\n" <|
    ["import Examples.OverlapEdit", "import Examples.ScriptReplay"] ++ sources srcPath path rs ms ++ [
    s!"theorem replay : Evidence src matrix {reprStr route} {reprStr program} {obs} {inputs} {render claim} :=",
    s!"  replay_edit (rs := rs) (ms := ms) {readProof src} {readProof matrix}",
    "    (by decide +kernel) (by decide +kernel)"]

private def command (srcPath src : String) (args : List String) : IO (Except String String) := do
  match args with
  | ["expand", program] =>
    return do
      let d ← validated (rows src) program
      return String.intercalate "\n" (d.matrix.map (String.intercalate " "))
  | ["diff", file, program] =>
    let other ← IO.FS.readFile file
    return do
      differences (← validated (rows src) program) (← validated (rows other) program)
  | "witness" :: file :: edge :: i :: j :: label :: status :: route :: program :: x :: v :: y :: w :: rest =>
    let matrix ← IO.FS.readFile file
    let path ← IO.FS.realPath file
    return do
      let tag ← match status with
        | "allowed" => pure Status.allowed
        | "suppressed" => pure Status.suppressed
        | _ => throw "expected allowed or suppressed"
      witness srcPath path.toString src matrix route program
        ⟨edge, ← number i, ← number j, label, tag⟩
        ⟨← number x, ← number v, ← number y, ← number w⟩ (← expected rest)
  | mode :: file :: route :: program :: x :: v :: y :: w :: rest =>
    let want ← match mode, rest with
      | "emit", [] => pure none
      | "expect", _ => match expected rest with
        | .ok c => pure (some c)
        | .error msg => return .error msg
      | _, _ => return .error "expected emit or expect with claim"
    let matrix ← IO.FS.readFile file
    let path ← IO.FS.realPath file
    return do
      emit srcPath path.toString src matrix route program
        ⟨← number x, ← number v, ← number y, ← number w⟩ want
  | _ => return .error "expected expand PROGRAM, diff FILE PROGRAM or emit/expect FILE ROUTE PROGRAM X V Y W [CLAIM], or witness FILE EDGE I J LABEL STATUS ROUTE PROGRAM X V Y W CLAIM"

def main (args : List String) : IO UInt32 := do
  let path :: rest := args | IO.eprintln "expected group file"; return 1
  match ← command (← IO.FS.realPath path).toString (← IO.FS.readFile path) rest with
  | .error msg => IO.eprintln msg; return 1
  | .ok text => IO.println text; return 0
