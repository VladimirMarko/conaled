import Examples.EquationScript

open SquareKit SquareKit.FiniteTheory SquareKit.FiniteTheory.Script
open FirstOrderCompiler

namespace Proposals
variable {σ τ : Vocabulary}

structure Candidate {τ : Vocabulary} (b : Stage τ) where
  name : String
  term : Done b.axioms
  extra : List Row := []

def fresh (used : List String) : String :=
  let names := (List.range (used.length + 1)).map fun i => s!"auto{i}"
  (names.find? fun n => !used.contains n).getD "auto"

def variants (b : Stage τ) (used : List String) : List (Candidate b) :=
  let (laws,steps) := b.proofs.partition fun (n,_) => b.axioms.any (·.name == n)
  let basic : List (Candidate b) := (laws ++ steps).map fun (n,d) => ⟨n,d,[]⟩
  let key := fresh used
  basic ++ basic.map fun c => ⟨key,c.term.swap,[["reverse",key,c.name]]⟩

def names (rs : List Row) := rs.filterMap fun r => r[1]?

/-- Try single references first, then one exact join. Helpers only name
the chosen derivation. No proposal becomes a premise of a later search. -/
def candidates (b : Stage τ) (used : List String) : List (Candidate b) :=
  let single := variants b used
  single ++ single.flatMap fun left =>
    let taken := names left.extra ++ used
    (variants b taken).filterMap fun right => do
      let .ok d := left.term.join right.term | none
      let key := fresh (names right.extra ++ taken)
      return ⟨key,d,left.extra ++ right.extra ++ [["chain",key,left.name,right.name]]⟩

def route {b : Stage τ} (fuel : Nat) (law : String) (u w : Program τ)
    (c : Candidate b) : Option Row := do
  if let .ok _ := c.term.asProof u w then return ["send",law,c.name]
  let .ok p := c.term.suggest u w fuel | none
  return "align" :: law :: c.name :: p.tokens

structure PlanSet where
  extra : List Row := []
  selected : List Row := []
  report : List String := []

def select (fuel : Nat) (a : Axioms σ) (b : Stage τ) (i : Translation.MapOf σ τ) :
    Except String PlanSet := do
  let mut out : PlanSet := {}
  let mut used := b.proofs.map Prod.fst
  for law in a do
    let u := Interpretation.translate i law.lhs
    let w := Interpretation.translate i law.rhs
    let options := (candidates b used).filterMap fun c =>
      (route fuel law.name u w c).map fun r => (c,r)
    let (pick,row) :: _ := options | throw s!"no proposal for {law.name}"
    used := names pick.extra ++ used
    let lines := options.map fun (c,r) =>
      let steps := String.intercalate " | " ((c.extra ++ [r]).map (String.intercalate " "))
      s!"{steps} uses {c.term.uses}"
    out := ⟨out.extra ++ pick.extra,out.selected ++ [row],out.report ++ lines⟩
  return out

def suggest (fuel : Nat) (maps script : List Row) : Except String (List Row × List String) := do
  let j ← Translation.read maps
  let c ← Script.read j script
  unless c.first.isEmpty && c.second.isEmpty do throw "expected empty first and second"
  let f ← select fuel c.source.axioms c.middle j.first
  let g ← select fuel c.middle.axioms c.target j.second
  let [front,tail] := script.splitOn ["target"] | throw "expected one target"
  let out := front ++ f.extra ++ [["target"]] ++ tail.takeWhile (· != ["first"]) ++ g.extra ++
    [["first"]] ++ f.selected ++ [["second"]] ++ g.selected
  let checked ← Script.read j out
  let _ ← certifyAll checked.source.axioms checked.middle j.first checked.first
  let _ ← certifyAll checked.middle.axioms checked.target j.second checked.second
  return (out, ["first"] ++ f.report ++ ["second"] ++ g.report)

end Proposals

def main (args : List String) : IO UInt32 := do
  let [maps,script,n] := args | IO.eprintln "expected MAPS SCRIPT STEPS"; return 1
  let some fuel := n.toNat? | IO.eprintln "expected natural step bound"; return 1
  match Proposals.suggest fuel (rows (← IO.FS.readFile maps)) (rows (← IO.FS.readFile script)) with
  | .error msg => IO.eprintln msg; return 1
  | .ok (out,report) =>
    for msg in report do IO.eprintln msg
    for row in out do IO.println (String.intercalate " " row)
    return 0
