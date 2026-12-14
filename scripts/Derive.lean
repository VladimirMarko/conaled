import Examples.ScriptReplay

open SquareKit.FiniteTheory SquareKit.FiniteTheory.Script

private def report {σ τ : Vocabulary} (stage : String) (a : Axioms σ) (b : Stage τ)
    (i : Translation.MapOf σ τ) (rs : List Row) : String := Id.run do
  let .ok refs := references a rs | return ""
  let mut lines := []
  for k in List.finRange a.length do
    let status := match certifyOne a b i refs k with
      | .ok _ => "ok"
      | .error msg => msg
    lines := s!"{stage} {(a.get k).name} {status}" :: lines
  return String.intercalate "\n" lines.reverse

private def explain (r : Request) (msg : String) :=
  let c := r.chain
  let f := report "first" c.source.axioms c.middle r.job.first c.first
  let g := report "second" c.middle.axioms c.target r.job.second c.second
  s!"{msg}\n{f}\n{g}"

private def describe (s : Summary) :=
  s!"{s.lhs} = {s.rhs}\nsource {String.intercalate " " s.source}\n" ++
  s!"middle {String.intercalate " " s.middle}\ntarget {String.intercalate " " s.target}"

private def emit (maps script source text : String) (ms rs : List Row) (label model : String) (c : Claim) :=
  let result := match c with
    | .proved s =>
      s!"(.proved ⟨{reprStr s.lhs}, {reprStr s.rhs}, {reprStr s.source}, " ++
      s!"{reprStr s.middle}, {reprStr s.target}⟩)"
    | .counter x v l u => s!"(.counter {x} {v} {l} {u})"
  "import Examples.ScriptReplay\n" ++
  "open SquareKit.FiniteTheory SquareKit.FiniteTheory.Script\n" ++
  s!"def maps := include_str {reprStr maps}\n" ++
  s!"def script := include_str {reprStr script}\n" ++
  s!"def ms : List Row := {reprStr ms}\n" ++
  s!"def rs : List Row := {reprStr rs}\n" ++
  s!"theorem replay : Verified maps script ms rs {reprStr label} {reprStr model} {result} :=\n" ++
  s!"  verify (from_lines {reprStr (source.splitOn "\n")} (by decide +kernel) (by decide +kernel))\n" ++
  s!"    (from_lines {reprStr (text.splitOn "\n")} (by decide +kernel) (by decide +kernel))\n" ++
  "    (by decide +kernel)"

private def getClaim (r : Request) (mode : String) (args : List String) :
    Except String Claim := do
  unless r.test do throw "model fails target laws"
  match mode,args with
  | "counter",[a,b] =>
    let x ← number a
    let v ← number b
    if h : x < r.job.n + 1 ∧ v < r.job.n + 1 then
      let l := r.trial.answer r.source.lhs ⟨x,h.1⟩ ⟨v,h.2⟩
      let u := r.trial.answer r.source.rhs ⟨x,h.1⟩ ⟨v,h.2⟩
      if l = u then throw "both results agree"
      return .counter x v l u
    else throw "input out of range"
  | "check",[] | "emit",[] =>
    match r.transfer with
    | .error msg => throw (explain r msg)
    | .ok t => return .proved t.describe
  | _,_ => throw "expected check or emit without inputs, or counter with X V"

def main (args : List String) : IO UInt32 := do
  let maps :: script :: mode :: label :: model :: extra := args
    | IO.eprintln "expected MAPS SCRIPT MODE PROOF MODEL [X V]"; return 1
  let source ← IO.FS.readFile maps
  let text ← IO.FS.readFile script
  let ms := rows source
  let rs := rows text
  match (resolve ms rs label model).bind (getClaim · mode extra) with
  | .error msg => IO.eprintln msg; return 1
  | .ok c =>
    if let ("check", .proved s) := (mode,c) then IO.println (describe s)
    else IO.println (emit (← IO.FS.realPath maps).toString (← IO.FS.realPath script).toString
      source text ms rs label model c)
    return 0
