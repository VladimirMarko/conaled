import Examples.PathComparison
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation

private def test : List String → Except String Test
  | ["all"] => return .all
  | ["empty"] => return .empty
  | ["separate",x,v,y,w,l,r] => do
    return .separate (← number x) (← number v) (← number y) (← number w) (← number l) (← number r)
  | _ => throw "expected all, empty or separate X V Y W LEFT_RESULT RIGHT_RESULT"

private def claim : Test → String
  | .all => ".all"
  | .empty => ".empty"
  | .separate x v y w l r => s!"(.separate {x} {v} {y} {w} {l} {r})"

private def endpoint (e : Endpoint) := s!"⟨{reprStr e.name}, {reprStr e.labels}⟩"

private def literal (text : String) :=
  s!"(Script.from_lines {reprStr (text.splitOn "\n")} (by decide +kernel) (by decide +kernel))"

private def emit (left right src dst name : String) (a b : Endpoint) (t : Test) :
    Except String String := do
  let xs := rows src
  let ys := rows dst
  let d ← fork xs ys name a b
  unless d.accepts t do
    match t with
    | .all =>
      unless d.Covered do throw "no related inputs"
      for p in d.source.attach do
        unless Destination.Check d.link d.left d.right p do
          throw s!"failed comparison for {p.val.name}"
      throw "comparison failed"
    | .empty => throw "there are related inputs"
    | .separate .. => throw "expected related inputs, exact results and unequal output labels"
  return String.intercalate "\n" [
    "import Examples.PathComparison",
    "import Examples.ScriptReplay",
    "open SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation",
    s!"def left := include_str {reprStr left}",
    s!"def right := include_str {reprStr right}",
    s!"def xs : List Row := {reprStr xs}",
    s!"def ys : List Row := {reprStr ys}",
    s!"theorem replay : Fork.Evidence left right {reprStr name} {endpoint a} {endpoint b} {claim t} :=",
    s!"  Fork.certify (xs := xs) (ys := ys) {literal src} {literal dst} (by decide +kernel)"]

def main (args : List String) : IO UInt32 := do
  let x :: l :: ls :: y :: r :: rs :: name :: rest := args
    | IO.eprintln "expected FILE MODEL LABELS FILE MODEL LABELS PROGRAM CLAIM"; return 1
  let left ← IO.FS.realPath x
  let right ← IO.FS.realPath y
  let src ← IO.FS.readFile left
  let dst ← IO.FS.readFile right
  let result : Except String String := do
    let a := Endpoint.mk l (← (ls.splitOn ":").mapM number)
    let b := Endpoint.mk r (← (rs.splitOn ":").mapM number)
    emit left.toString right.toString src dst name a b (← test rest)
  match result with
  | .ok text => IO.println text; return 0
  | .error msg => IO.eprintln msg; return 1
