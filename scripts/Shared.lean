import Examples.SharedReplay
open SquareKit.FiniteTheory SquareKit.FiniteTheory.Shared

private def numberList (ns : List Nat) := String.intercalate ":" (ns.map toString)

private def label (q : Query) := s!"{q.path} {q.program} {q.law} {q.model}"

private def assignments (name : String) (rs : Rows) :=
  String.intercalate "\n" (rs.map fun row => String.intercalate " " (name :: row))

private def showReport (q : Query) (r : Report) : String := String.intercalate "\n" [
  "query " ++ label q, "uses " ++ String.intercalate " " r.names, "term " ++ r.program,
  s!"law {r.transfer.lhs} = {r.transfer.rhs}",
  assignments "first" r.first, assignments "second" r.second,
  "source " ++ String.intercalate " " r.transfer.source,
  "middle " ++ String.intercalate " " r.transfer.middle,
  "target " ++ String.intercalate " " r.transfer.target,
  s!"size {r.size}", "outputs " ++ numberList r.outputs.flatten]

private def showTransfer (s : Script.Summary) : String :=
  s!"⟨{reprStr s.lhs}, {reprStr s.rhs}, {reprStr s.source}, {reprStr s.middle}, {reprStr s.target}⟩"

private def emit (paths texts : List String) (claims : List (Query × Report)) := Id.run do
  let mut parts := ["import Examples.SharedReplay", "open SquareKit.FiniteTheory SquareKit.FiniteTheory.Shared"]
  let mut inputs := []
  let mut tokens := []
  let mut proofs := []
  for path in paths, text in texts, i in [:texts.length] do
    let name := s!"file{i}"
    let ts := s!"rows{i}"
    let h := s!"read{i}"
    inputs := name :: inputs
    tokens := ts :: tokens
    proofs := h :: proofs
    parts := parts ++ [
      s!"def {name} := include_str {reprStr path}",
      s!"def {ts} : Rows := {reprStr (rows text)}",
      s!"theorem {h} : rows {name} = {ts} :=",
      s!"  Script.from_lines {reprStr (text.splitOn "\n")} (by decide +kernel) (by decide +kernel)"]
  let files := String.intercalate ", " inputs.reverse
  let rs := String.intercalate " ++ " tokens.reverse
  let hs := String.intercalate ", " proofs.reverse
  parts := parts ++ [
    s!"def inputs := [{files}]",
    s!"def tokens := {rs}",
    "theorem readInputs : inputs.flatMap rows = tokens := by",
    s!"  simp only [inputs, tokens, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, {hs}]"]
  for (q,r) in claims, i in [:claims.length] do
    parts := parts ++ [
      s!"namespace Case{i}",
      s!"def selected : Query := ⟨{reprStr q.path}, {reprStr q.program}, {reprStr q.law}, {reprStr q.model}⟩",
      s!"def answer : Report := ⟨{reprStr r.names}, {reprStr r.program}, " ++
        s!"{reprStr r.first}, {reprStr r.second}, {showTransfer r.transfer}, " ++
        s!"{r.size}, {reprStr r.outputs}⟩",
      "theorem replay : Evidence inputs selected answer := verify readInputs (by decide +kernel)",
      s!"end Case{i}"]
  return String.intercalate "\n" parts

private def query (book : Book) (q : Query) : Except String Report := do
  try
    (← book.resolve q).report
  catch msg => throw s!"{label q}: {msg}"

private def checkClaims (book : Book) : List String → Except String (List (Query × Report))
  | [] => pure []
  | route :: name :: law :: model :: proofs :: values :: rest => do
    let q : Query := ⟨route,name,law,model⟩
    let r ← query book q
    let marks := if proofs = "-" then [] else proofs.splitOn ":"
    unless r.transfer.target = marks do throw s!"{label q}: unexpected leaves: {r.transfer.target}"
    let ns ← (values.splitOn ":").mapM number
    unless ns = r.outputs.flatten do throw s!"{label q}: unexpected outputs: {numberList r.outputs.flatten}"
    return (q,r) :: (← checkClaims book rest)
  | _ => throw "expected PATH PROGRAM LAW MODEL LEAVES OUTPUTS"

private def command (paths texts : List String) (args : List String) : Except String String := do
  let book ← Shared.read (texts.flatMap rows)
  match args with
  | ["show",route,name,law,model] =>
    let q : Query := ⟨route,name,law,model⟩
    return showReport q (← query book q)
  | mode :: claims@(_ :: _) =>
    unless mode = "emit" ∨ mode = "expect" do throw "expected show, expect or emit"
    let pairs ← checkClaims book claims
    if mode = "emit" then return emit paths texts pairs
    return String.intercalate "\n" (pairs.map fun (q,r) => showReport q r)
  | _ => throw "expected show/expect/emit PATH PROGRAM LAW MODEL [LEAVES OUTPUTS]"

def main (args : List String) : IO UInt32 := do
  let [files,rest] := args.splitOn "--" | IO.eprintln "expected FILE... -- COMMAND"; return 1
  if files.isEmpty then IO.eprintln "expected a file"; return 1
  let paths ← files.mapM fun f => do return (← IO.FS.realPath (System.FilePath.mk f)).toString
  let texts ← paths.mapM fun p => IO.FS.readFile p
  match command paths texts rest with
  | .ok text => IO.println text; return 0
  | .error e => IO.eprintln e; return 1
