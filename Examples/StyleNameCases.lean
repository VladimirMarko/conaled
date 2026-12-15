import Examples.StyleNameWork

namespace StyleRepair.TextEdit.Names
open Incremental.Postings

def useName (c : Char) : Line := ⟨.named,[':',c]⟩
def sample : Source :=
  ⟨none,[⟨.named,[':','α','?']⟩,useName 'b',⟨.upper,['é']⟩]⟩
def source := bytes "-\nx:α?\nx:b\nSé\n"

theorem parsed : recognize source = some sample := by decide

def patch (rev i n : Nat) (s : String) : Action := .edit ⟨rev,⟨i,n,bytes s⟩⟩

private theorem named_history (env : Scope) (as : List Action) (k : Nat) :
    let s := as.foldl step (start env sample 8)
    let r := as.foldl spec ⟨env,tag source sample 8⟩
    Matches s.doc r.raw ∧ next s k = fresh r k :=
  correct parsed env 8 as k

private def initial := start [] sample 8
private def bound := step initial (.bind 'α' (some false))
private def both := step bound (.bind 'b' (some true))
private def added := step both (patch 0 8 0 "x:γ\n")
private def clear := step added (.bind 'b' none)
private def deleted := step clear (patch 1 13 1 "s")
private def stale := step clear (patch 0 13 1 "s")
private def broken := step initial (patch 0 5 0 "Q")

private theorem byte_edits : next initial 0 = some (2,.unbound) ∧ next initial 5 = some (8,.unbound) ∧
    next bound 0 = some (8,.unbound) ∧ next both 0 = some (12,.oldSpelling) ∧
    next added 0 = some (8,.unbound) ∧ added.doc.selected = some 13 ∧
    next clear 9 = some (13,.unbound) ∧ next deleted 9 = some (17,.oldSpelling) ∧
    deleted.doc.selected = none ∧ stale.doc.status = .stale ∧
    stale.table = clear.table ∧ broken.doc.status = .malformed ∧ broken.table = initial.table :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide,by decide⟩

private theorem shadowing_and_spelling : resolve [('a',false),('a',true)] none 'a' = some false ∧
    resolve (change [('a',false),('a',true)] 'a' none) none 'a' = none ∧
    resolve (change [('x',false)] 'x' none) (some true) 'x' = some true ∧
    name ⟨.named,[':','e','́']⟩ ≠ name (useName 'é') ∧
    format.key ⟨.stamp,[':','α']⟩ = none := by decide

-- Even with identical key order, counts and final positions lose the
-- first occurrence past an interior cursor.
private def swapped (a b : Char) :=
  start [('b',true)] ⟨none,(['a','b',a,b,'a','b'].map useName)⟩ 2

private def shape (s : State) (c : Char) :=
  let ns := positions (some c) s.table
  (ns.length,reach ns)

private theorem reach_collision : summary (swapped 'a' 'b').table = summary (swapped 'b' 'a').table ∧
    shape (swapped 'a' 'b') 'a' = shape (swapped 'b' 'a') 'a' ∧
    shape (swapped 'a' 'b') 'b' = shape (swapped 'b' 'a') 'b' ∧
    next (swapped 'a' 'b') 10 = some (10,.unbound) ∧
    next (swapped 'b' 'a') 10 = some (14,.unbound) := by decide

def letter (i : Nat) := Char.ofNat (65 + i)

def trial (n d : Nat) : IO Unit := do
  let ls := (List.range n).map fun i => useName (letter (i % d))
  let env := (List.range d).map fun i => (letter i,false)
  let s := start env ⟨none,ls⟩ 2
  let exposed := step s (.bind (letter 0) none)
  let edited := step exposed (patch 0 2 0 "x:é\n")
  let late := 2 + (n-1) * 4
  let lastA := 2 + (n-d) * 4
  unless edited.doc.status == Status.accepted && [s,exposed,edited].all
      (fun u => [0,2,lastA,late,late+5,late+10].all (checked u)) do
    throw (IO.userError "posting query mismatch")
  IO.println s!"setup {setup ls} change {changes exposed edited.doc.source.rows}"
  for (u,k) in [(s,2),(exposed,2),(exposed,lastA),(exposed,late),(edited,2)] do
    IO.println s!"{repr (next u k)} {traffic u k}"

end StyleRepair.TextEdit.Names
