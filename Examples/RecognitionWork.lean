import Examples.OrderedRecognition

/-! Compare eager Boolean answers under valid point substitutions. -/
namespace Examples.RecognitionWork
open LanguageDerivatives Incremental.Ordered OrderedRecognition Letter
variable {A : Type} {q n : Nat} (m : Machine A (Fin q)) (s : Fin q)

def fresh (w : Vector A n) := m.nullable (w.foldl m.next s)

theorem fresh_eq (w : Vector A n) : fresh m s w = m.run s w.toList := by
  unfold fresh
  rw [← Vector.foldl_toList]
  generalize w.toList = xs
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih _

structure Counts where
  edits : Nat := 0
  joins : Nat := 0
  steps : Nat := 0
  stops : Nat := 0
  accepts : Nat := 0
  deriving Repr

def compareRuns (xs : List A) (ps : List (Nat × A)) : Except String Counts := do
  let n := xs.length
  let mut w : Vector A n := ⟨xs.toArray,by simp [n]⟩
  let mut t := Segment.prepare (letter m) xs
  let mut v := Suffix.init m s w
  let start := m.run s xs
  unless start == fresh m s w && start == accept m s t.effect &&
      start == m.nullable v[n] do throw "initialization"
  let mut c : Counts := { accepts := start.toNat }
  for (i,a) in ps do
    if h : i < n then
      w := w.set i a
      let z := Segment.replace (letter m) a t i
      let u := Suffix.fill m true w (n-i) i v
      t := z.tree
      v := u.states
      let ok := m.run s w.toList
      unless ok == fresh m s w && ok == accept m s t.effect &&
          ok == m.nullable v[n] do throw s!"disagreement after {c.edits+1}"
      c := {
        edits := c.edits + 1
        joins := c.joins + z.joins
        steps := c.steps + (u.stop-i)
        stops := c.stops + u.converged.toNat
        accepts := c.accepts + ok.toNat }
    else throw s!"invalid position {i}"
  return c

def tables (n q : Nat) (c : Counts) : Nat × Nat :=
  let j := n-1+c.joins
  (2*q*j + c.edits+1, q*(max 1 n+c.edits+j))

/-- Setup and complete horizon, for fresh, suffix and tree. -/
def costs (n q : Nat) (c : Counts) : List Nat :=
  let e := c.edits
  let o := e+1
  let j := n-1
  let (reads,writes) := tables n q c
  let scan := 2*n + e + 2*n*o + 2*o
  let replay := 2*n + (n+1) + 4*n + e + 6*c.steps - c.stops + 3*o
  let tree := 3*n + 3*max 1 (n+j) + j + 2*e + 8*c.joins +
    q*(n+e) + reads + writes + 2*o
  [scan,replay,tree]

def line (label : String) (xs : List A) (ps : List (Nat × A)) : Except String String := do
  let c ← compareRuns m s xs ps
  let sizes := [xs.length,q,c.edits,c.joins,c.steps,c.stops,c.accepts]
  let (r,w) := tables xs.length q c
  return s!"{label} {sizes} [{r}, {w}] {costs xs.length q c}"

def switchAt (i : Nat) := (List.replicate 16 [(i,advance),(i,keep)]).flatten

def report : Except String (List String) := do
  let short := List.replicate 16 keep
  let long := List.replicate 256 keep
  let early := switchAt 0
  return [
    ← line toggle 0 "empty" [] [],
    ← line toggle 0 "expose" [reset,keep] edits,
    ← line toggle 0 "short" short early,
    ← line toggle 0 "early" long early,
    ← line toggle 0 "late" long (switchAt 255),
    ← line toggle 0 "reset" (long.set 1 reset) early,
    ← line toggle 0 "noop" long (List.replicate 32 (0,keep)),
    ← line (counter 1) 0 "two" long early,
    ← line (counter 7) 0 "eight" long early,
    ← line (counter 31) 0 "wide" long early,
    ← line (counter 7) 0 "short8" short early]

private def alphabet := [keep,reset,advance]

private def words : Nat → List (List Letter)
  | 0 => [[]]
  | k+1 => (words k).flatMap (fun t => alphabet.map (· :: t))

/-- Exhaust all pairs of legal substitutions at lengths one through four. -/
def checkPairs : Except String Nat := do
  let mut n := 0
  for k in List.range 5 do
    let ops := (List.range k).flatMap fun i => alphabet.map (i,·)
    for w in words k do
      for a in ops do
        for b in ops do
          let _ ← compareRuns toggle 0 w [a,b]
          let _ ← compareRuns (counter 2) 0 w [a,b]
          n := n + 2
  return n

def display : IO Unit := do
  match checkPairs with
  | .ok n => IO.println s!"histories {n}"
  | .error e => throw (IO.userError e)
  match report with
  | .ok lines => for l in lines do IO.println l
  | .error e => throw (IO.userError e)

end Examples.RecognitionWork
