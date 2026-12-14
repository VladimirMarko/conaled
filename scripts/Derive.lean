import Examples.ScriptReplay
import Examples.ReplayText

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

private def witness (src : String) :=
  s!"(from_lines {reprStr (src.splitOn "\n")} (by decide +kernel) (by decide +kernel))"

private def prepare (role path : String) (characters : Bool) : IO UInt32 := do
  let some moduleName := (match role with
    | "maps" => some "PreparedMaps"
    | "proofs" => some "PreparedProofs"
    | "theory" => some "PreparedTheory"
    | _ => none)
    | IO.eprintln "expected maps, proofs or theory"; return 1
  let src ← IO.FS.readFile path
  let file := (← IO.FS.realPath path).toString
  if characters then
    IO.println (ReplayText.header ++ ReplayText.block moduleName src (some file))
    return 0
  let header := "import Examples.ScriptReplay\n"
  let proof := s!"theorem read : rows input = data :=\n  {witness src}\n"
  IO.println <| header ++
    "open SquareKit.FiniteTheory SquareKit.FiniteTheory.Script\n" ++
    s!"namespace {moduleName}\n" ++
    s!"def input := include_str {reprStr file}\n" ++
    s!"def data : List Row := {reprStr (rows src)}\n" ++
    proof ++
    "theorem current (text : String) (same : text = input) : rows text = data :=\n" ++
    "  (congrArg rows same).trans read\n" ++
    s!"end {moduleName}"
  return 0

private def emit (route : ReplayText.Mode) (maps script source text : String) (ms rs : List Row)
    (label model : String) (c : Claim) :=
  let result := match c with
    | .proved s =>
      s!"(.proved ⟨{reprStr s.lhs}, {reprStr s.rhs}, {reprStr s.source}, " ++
      s!"{reprStr s.middle}, {reprStr s.target}⟩)"
    | .counter x v l u => s!"(.counter {x} {v} {l} {u})"
  let (imports, first, second, hm, hr) := if route == .inlineText then
      (ReplayText.header ++ ReplayText.block "InlineMaps" source ++ "\n" ++
        ReplayText.block "InlineProofs" text, "InlineMaps.data", "InlineProofs.data",
        ReplayText.agreement "InlineMaps" "maps", ReplayText.agreement "InlineProofs" "script")
    else if route == .reuse then
      ("import PreparedMaps\nimport PreparedProofs", "PreparedMaps.data", "PreparedProofs.data",
        "(PreparedMaps.current maps rfl)", "(PreparedProofs.current script rfl)")
    else ("import Examples.ScriptReplay", reprStr ms, reprStr rs, witness source, witness text)
  imports ++ "\nopen SquareKit.FiniteTheory SquareKit.FiniteTheory.Script\n" ++
  s!"def maps := include_str {reprStr maps}\n" ++
  s!"def script := include_str {reprStr script}\n" ++
  s!"def ms : List Row := {first}\n" ++
  s!"def rs : List Row := {second}\n" ++
  s!"theorem replay : Verified maps script ms rs {reprStr label} {reprStr model} {result} :=\n" ++
  s!"  verify {hm}\n    {hr}\n    (by decide +kernel)"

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
  | _,_ => throw "expected check, emit, inline or reuse without inputs, or counter, inline-counter or reuse-counter with X V"

def main (args : List String) : IO UInt32 := do
  if let ["expand", maps, script, count] := args then
    let some fuel := count.toNat? | IO.eprintln "expected step bound"; return 1
    let ms := rows (← IO.FS.readFile maps)
    let rs := rows (← IO.FS.readFile script)
    match expand ms rs fuel with
    | .error msg => IO.eprintln msg; return 1
    | .ok out =>
      for row in out do IO.println (String.intercalate " " row)
      return 0
  if let ["prepare", role, path] := args then return ← prepare role path false
  if let ["prepare-characters", role, path] := args then return ← prepare role path true
  let maps :: script :: mode :: label :: model :: extra := args
    | IO.eprintln ("expected prepare or prepare-characters ROLE PATH, " ++
        "expand MAPS SCRIPT STEPS or MAPS SCRIPT MODE PROOF MODEL [X V]")
      return 1
  let source ← IO.FS.readFile maps
  let text ← IO.FS.readFile script
  let ms := rows source
  let rs := rows text
  let (route, request) := match mode with
    | "inline" => (ReplayText.Mode.inlineText, "emit")
    | "inline-counter" => (.inlineText, "counter")
    | "reuse" => (.reuse, "emit")
    | "reuse-counter" => (.reuse, "counter")
    | other => (.lines, other)
  match (resolve ms rs label model).bind (getClaim · request extra) with
  | .error msg => IO.eprintln msg; return 1
  | .ok c =>
    if let ("check", .proved s) := (mode,c) then IO.println (describe s)
    else IO.println (emit route (← IO.FS.realPath maps).toString (← IO.FS.realPath script).toString
      source text ms rs label model c)
    return 0
