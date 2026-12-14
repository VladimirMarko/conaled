import Lean.Util.Diff
import Examples.ProofProposals
import Examples.SharedReplay

open SquareKit SquareKit.FiniteTheory SquareKit.FiniteTheory.Script
open SquareKit.FiniteTheory.Shared FirstOrderCompiler

namespace Repair

def line (r : Row) := String.intercalate " " r

def repairStage {σ τ : Vocabulary} (fuel : Nat) (reserved : List String)
    (a : Axioms σ) (b : Stage τ)
    (i : Translation.MapOf σ τ) (original : Rows) : Except String (Rows × Rows) := do
  let refs ← references a original
  let mut used := reserved
  let mut assignments := original
  let mut helpers := []
  for k in List.finRange a.length do
    if let .ok _ := certifyOne a b i refs k then continue
    let law := a.get k
    let u := Interpretation.translate i law.lhs
    let w := Interpretation.translate i law.rhs
    let some (c,row) := (Proposals.candidates b used).findSome? fun c =>
      (Proposals.route fuel law.name u w c).map (c,·)
      | throw s!"no proposal for {law.name} within search bounds"
    used := Proposals.names c.extra ++ used
    helpers := helpers ++ c.extra
    if assignments.any (·[1]? == some law.name) then
      assignments := assignments.map fun r => if r[1]? == some law.name then row else r
    else
      assignments := assignments ++ [row]
  return (helpers,assignments)

def blocks (rs : Rows) := (rs.splitOn ["end"]).dropLast

def replace (changes : List (String × Rows)) (rs : Rows) : Rows :=
  (blocks rs).flatMap fun rows =>
    let body := match rows with
      | ["part",key] :: _ => (changes.lookup key).map (["part",key] :: ·) |>.getD rows
      | _ => rows
    body ++ [["end"]]

def propose (reset : Bool) (b : Book) (q : Query) (rs : Rows) (fuel : Nat)
    (reserved : List String) : Except String Rows := do
  let .assemble src mid fst dst snd srcProof m t f g ← fetch b q.path | throw "expected an assembly"
  let keys := [src,mid,fst,dst,snd,srcProof,m,t,f,g]
  unless [m,t,f,g].all (fun k => keys.count k == 1) do throw "overlapping proof parts"
  let r := (← b.resolve q).proof
  let (u,x) ← repairStage fuel reserved r.chain.source.axioms r.chain.middle r.job.first (if reset then [] else r.chain.first)
  let (v,y) ← repairStage fuel reserved r.chain.middle.axioms r.chain.target r.job.second (if reset then [] else r.chain.second)
  return replace [(m,(← b.fragment m) ++ u),(t,(← b.fragment t) ++ v),(f,x),(g,y)] rs

def queryList : List String → Except String (List Query)
  | [] => pure []
  | p :: n :: l :: m :: xs => return ⟨p,n,l,m⟩ :: (← queryList xs)
  | _ => throw "expected PATH PROGRAM LAW MODEL"

def label (q : Query) := line [q.path,q.program,q.law,q.model]

def assignments {σ τ : Vocabulary} (stage : String) (a : Axioms σ) (b : Stage τ)
    (i : Translation.MapOf σ τ) (rs : Rows) : Except String (List (String × String)) := do
  let refs ← references a rs
  (List.finRange a.length).mapM fun k => do
    let d ← certifyOne a b i refs k
    let deps := (Equation.used d).map fun j => (b.axioms.get j).name
    return (s!"{stage} {(a.get k).name}",line deps)

def leaves (r : Request) : Except String (List (String × String)) := do
  let x ← assignments "first" r.chain.source.axioms r.chain.middle r.job.first r.chain.first
  let y ← assignments "second" r.chain.middle.axioms r.chain.target r.job.second r.chain.second
  return x ++ y

def changes (a b : List (String × String)) :=
  ((a.map Prod.fst ++ b.map Prod.fst).eraseDups).map fun k =>
    s!"{k} {(a.lookup k).getD "(absent)"} -> {(b.lookup k).getD "(absent)"}"

def delta (left right : Rows) : List String := Id.run do
  let mut old := 1
  let mut new := 1
  let mut messages := []
  for (action,row) in Lean.Diff.diff left.toArray right.toArray do
    match action with
    | .skip =>
      old := old+1
      new := new+1
    | .delete =>
      messages := s!"{old} - {line row}" :: messages
      old := old+1
    | .insert =>
      messages := s!"{new} + {line row}" :: messages
      new := new+1
  return messages.reverse

def assess (before after : Book) (q : Query) : Except String (List String) := do
  let pre ← (before.resolve q).mapError (fun msg => "baseline: " ++ msg)
  let post ← after.resolve q
  let a ← pre.report.mapError (fun msg => "baseline: " ++ msg)
  let b ← post.report
  let outputs := if a.outputs = b.outputs then "unchanged" else "changed"
  return [s!"{label q} ok",s!"outputs {outputs}",
    s!"source {line a.transfer.source} -> {line b.transfer.source}",
    s!"middle {line a.transfer.middle} -> {line b.transfer.middle}",
    s!"target {line a.transfer.target} -> {line b.transfer.target}"] ++
    changes (← leaves pre.proof) (← leaves post.proof)

def compareBooks (mode : String) (old edited : Rows) (fuel : Nat) (queries : List Query) :
    Except String (Rows × List String) := do
  let q :: _ := queries | throw "expected a query"
  let before ← (Shared.read old).mapError (fun msg => "baseline: " ++ msg)
  let draft ← Shared.read edited
  let mut result := edited
  let mut report := ["input edits"] ++ delta old edited
  let mut failed := false
  match mode with
  | "repair" | "regenerate" =>
    -- A proof part can be shared with assignments outside the focus.
    -- Reserve even stale references, including those about to be reset.
    let reserved := ((old ++ edited).flatten.filter (·.startsWith "auto")).eraseDups
    report := report ++ reserved.map (fun n => s!"reserved {n}")
    match propose (mode == "regenerate") draft q edited fuel reserved with
    | .error msg =>
      failed := true
      report := report ++ [msg, "checking draft"]
    | .ok proposal =>
      result := proposal
      report := report ++ ["proposal edits"] ++ delta edited result
  | "check" => pure ()
  | _ => throw "expected repair, regenerate or check"
  let after ← Shared.read result
  for query in queries do
    match assess before after query with
    | .ok messages => report := report ++ messages
    | .error msg =>
      failed := true
      report := report ++ [s!"{label query} failed: {msg}"]
  if failed then throw (String.intercalate "\n" report)
  return (result,report)

/-- Keep the original spelling of unchanged rows, including blank lines.
Reparse the result before permitting any output. -/
def render (draft : String) (result : Rows) : Except String String := do
  let mut input := draft.splitOn "\n"
  let mut lines := #[]
  for (action,row) in Lean.Diff.diff (rows draft).toArray result.toArray do
    match action with
    | .insert => lines := lines.push (line row)
    | .delete | .skip =>
      let blanks := input.takeWhile (fun s => (rows s).isEmpty)
      lines := lines ++ blanks.toArray
      let raw :: rest := input.drop blanks.length | throw "row missing during rendering"
      if action == .skip then lines := lines.push raw
      input := rest
  let text := String.intercalate "\n" (lines.toList ++ input)
  unless rows text = result do throw "rendered rows differ from checked rows"
  return text

end Repair

def main (args : List String) : IO UInt32 := do
  let mode :: a :: b :: n :: rest := args | IO.eprintln "expected command and input"; return 1
  let some fuel := n.toNat? | IO.eprintln "expected step bound"; return 1
  let src := rows (← IO.FS.readFile a)
  let draft ← IO.FS.readFile b
  let dst := rows draft
  match (Repair.queryList rest).bind (Repair.compareBooks mode src dst fuel) with
  | .error e => IO.eprintln e; return 1
  | .ok (rs,msg) =>
    for m in msg do IO.eprintln m
    match Repair.render draft rs with
    | .error e => IO.eprintln e; return 1
    | .ok text => IO.print text
    return 0
