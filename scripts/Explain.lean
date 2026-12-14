import Examples.ExplanationReplay
open SquareKit SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation.Completion

private def node (o : Option Symbol) (v : Fin (rawWidth o) → String) : String :=
  match o with
  | none => s!"(.node none (fun i => if i.val = 0 then {v 0} else if i.val = 1 then {v 1} else {v 2}))"
  | some ⟨n,.nullary⟩ => s!"(.node (some ⟨{reprStr n},.nullary⟩) Fin.elim0)"
  | some ⟨n,.unary⟩ => s!"(.node (some ⟨{reprStr n},.unary⟩) (fun _ => {v 0}))"
  | some ⟨n,.binary⟩ => s!"(.node (some ⟨{reprStr n},.binary⟩) (fun i => if i.val = 0 then {v 0} else {v 1}))"

private def tree (p : Raw) := p.fold node fun (x,y) => s!"(.leaf ({x},{y}))"

private def render : Claim → String
  | .program p term => s!".program {tree p} {reprStr term}"
  | .corner p => s!".corner {tree p}"
  | .excluded => ".excluded"

private def literal (text : String) :=
  s!"(Script.from_lines {reprStr (text.splitOn "\n")} (by decide +kernel) (by decide +kernel))"

private def emit (left right request a b c : String) (cache : Bool) : Except String String := do
  let d ← resolve (rows a) (rows b) (rows c)
  let f := d.assess (d.discover cache)
  return String.intercalate "\n" [
    "import Examples.ExplanationReplay",
    "open SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation.Completion",
    s!"def leftFile := include_str {reprStr left}",
    s!"def rightFile := include_str {reprStr right}",
    s!"def requestFile := include_str {reprStr request}",
    s!"def xs : List Row := {reprStr (rows a)}",
    s!"def ys : List Row := {reprStr (rows b)}",
    s!"def rs : List Row := {reprStr (rows c)}",
    "def answer : Finding where",
    s!"  claim := {render f.claim}",
    s!"  fits := {f.fits}",
    s!"  left := {f.left}",
    s!"  right := {f.right}",
    "theorem checked : Verified leftFile rightFile requestFile answer :=",
    "  verify (xs := xs) (ys := ys) (rs := rs)",
    s!"    {literal a}",s!"    {literal b}",s!"    {literal c}",
    "    (by decide +kernel)"]

def main (args : List String) : IO UInt32 := do
  let [x,y,z,mode] := args | IO.eprintln "expected LEFT RIGHT REQUEST query|cache"; return 1
  unless mode == "query" || mode == "cache" do IO.eprintln "expected query or cache"; return 1
  let a ← IO.FS.realPath x
  let b ← IO.FS.realPath y
  let c ← IO.FS.realPath z
  match emit a.toString b.toString c.toString (← IO.FS.readFile a) (← IO.FS.readFile b)
    (← IO.FS.readFile c) (mode == "cache") with
  | .ok out => IO.println out; return 0
  | .error msg => IO.eprintln msg; return 1
