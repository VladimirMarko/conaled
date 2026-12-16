import Examples.Lexical

/-! Replay unchanged source occurrences against edited scopes and a direct resolver. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.Lexical
open Incremental.Lookup

def Cell.label : Cell → String
  | .order => "order"
  | .entry .localName s => s!"local.{s}"
  | .entry (.provider g) s => s!"{g}.{s}"

def Value.label : Value → String
  | .order gs => String.intercalate "," gs
  | .absent => "-"
  | .direct m c l => s!"{m}/{c}@{l}"
  | .alias k => s!"->{k}"

def Result.label : Result → String
  | .found .localName m c i => s!"local:{m}/{c}@{i}"
  | .found (.provider g) m c i => s!"{g}:{m}/{c}@{i}"
  | .missing k => s!"missing:{k}"
  | .cycle k => s!"cycle:{k}"
  | .limit k => s!"limit:{k}"
  | .invalid i => s!"invalid:{i.label}"

abbrev Entry := Record Cell Value Result

def detail (r : Entry) : String :=
  String.intercalate " " (r.1.label :: r.2.map fun (k,v) => s!"{k.label}={v.label}")

open Incremental.Ordered Incremental.Postings.Affected

abbrev Tree := Cache String Cell Value Result

def tally (i : Nat) : Tree → Nat × Nat × Nat
  | .empty => (0,0,0)
  | .leaf _ v => (1,if miss i v then 0 else 1,0)
  | .node _ v l r =>
    if miss i v then (1,0,0) else
      let a := tally i l
      let b := tally i r
      (1+a.1+b.1,a.2.1+b.2.1,1+a.2.2+b.2.2)

def replay (slots : List Cell) (uses : List String) (base edits : List (Cell × Value)) :
    Except String (Array String) := do
  let slot := fun c => slots.idxOf c
  let t := fun c => (base.lookup c).getD .absent
  let s := initial slot 8 t uses
  let .order (owner :: _) := t .order | throw "empty order"
  for k in uses do
    let a := (explicit owner k).run t
    unless a.1 = fresh t 8 [] k && a.2.length = 1 do throw "selection"
  let mut state := s
  let mut output := #[]
  let mut history := ([] : List (Cell × Value))
  for step in none :: edits.map some do
    let mut measured := (0,0,0)
    if let some d := step then
      measured := tally (slot d.1) state.2
      state := revise slot (resolve 8 []) state d
      history := d :: history
    output := output.push s!"# {measured.1} {measured.2.1} {measured.2.2}"
    let table := fun c => ((history++base).lookup c).getD .absent
    let rows := collect state.2 []
    unless rows = uses.map (fun k => (resolve 8 [] k).run table) &&
        rows.map Prod.fst = uses.map (fresh table 8 []) do throw "lookup"
    for r in rows do output := output.push (detail r)
  unless collect s.2 [] = uses.map (fun k => (resolve 8 [] k).run t) do throw "snapshot"
  return output

def display (slots : List Cell) (uses : List String) (base edits : List (Cell × Value)) :
    IO Unit := do
  match replay slots uses base edits with
  | .error why => throw (IO.userError why)
  | .ok rows => for row in rows do IO.println row

end Examples.Lexical
