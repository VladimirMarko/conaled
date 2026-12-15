import Examples.TransitionCodes
import Examples.RecognitionWork

/-! Repeat the vector and suffix comparisons with a checked product table. -/
namespace Examples.CodeWork
open LanguageDerivatives Incremental.Ordered OrderedRecognition Letter TransitionCodes RecognitionWork

variable {q k : Nat}

def preparation (q k a r : Nat) : Nat :=
  let supply := 1 + 2*a + 10*k*k + 4*k + 5*r
  let generate := k*(q+2) + r*(3+5*q)
  let injective := k*k*(2+3*q+1)
  let unit := 2+4*q
  let letters := a*(3+5*q)
  let product := k*k*(5+6*q)
  supply + generate + injective + unit + letters + product

def bill (n : Nat) (c : Counts) : Nat :=
  let j := n-1
  let o := c.edits+1
  let shape := 3*n + 3*max 1 (n+j) + j + 2*c.edits + 8*c.joins + 2*o
  shape + max 1 n + c.edits + 2*(j+c.joins) + 2*o

def trial (m : Machine Letter (Fin q)) (s : Fin q) (p : Recipe Letter k)
    (xs : List Letter) (ps : List (Nat × Letter)) : Except String (List Nat) := do
  let some d := check m (build m p) | throw "recipe"
  let c ← compareRuns m s xs ps
  let mut t := Segment.prepare (encode d) xs
  let mut w := xs
  let mut joins := 0
  unless accept m s (decode d t.effect) == m.run s w do throw "init"
  for (i,a) in ps do
    w := w.set i a
    let change := Segment.replace (encode d) a t i
    t := change.tree
    joins := joins+change.joins
    unless accept m s (decode d t.effect) == m.run s w do throw "edit"
  unless joins == c.joins do throw "changed path"
  let prep := preparation q k 3 (p.words.toList.map List.length).sum
  return [q,k,xs.length,ps.length,prep,bill xs.length c,prep+bill xs.length c] ++ costs xs.length q c

def replay : Except String (List (List Nat)) := do
  let long := List.replicate 256 keep
  let short := List.replicate 16 keep
  let early := switchAt 0
  let base := trial toggle 0 (recipe 0)
  return [
    ← base [] [], ← base [reset,keep] edits, ← base short early,
    ← base long early, ← base long (switchAt 255), ← base (long.set 1 reset) early,
    ← base long (List.replicate 32 (0,keep)),
    ← trial (counter 1) 0 (recipe 0) long early,
    ← trial (counter 7) 0 (recipe 6) long early,
    ← trial (counter 31) 0 (recipe 30) long early,
    ← trial (counter 7) 0 (recipe 6) short early,
    ← trial (padded 0 30) 0 (recipe 0) long early,
    ← trial (padded 0 62) 0 (recipe 0) long early,
    ← trial (counter 7) 0 (recipe 6) long (List.replicate 4 early).flatten ]

def report : Except String (List (List Nat)) := do
  let rows ← replay
  return rows ++ [← trial (lamps 4) 0 (lampsRecipe 4) (List.replicate 256 keep) (RecognitionWork.switchAt 0)]

def display : IO Unit := do
  match report with
  | .ok rows => for row in rows do IO.println s!"{row}"
  | .error e => throw (IO.userError e)

end Examples.CodeWork
