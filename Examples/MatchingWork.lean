import Examples.MatchingPairs

/-! Executable controls and operation counts for the two-factor query.
The independent reference reads raw signed records and enumerates pairs.
The scan uses the same grouping and atomic check as the indexes. -/
namespace Examples.MatchingWork
open Incremental Incremental.Matching Dijkstra.Store
variable {n : Nat} {S : Type}

open Examples.MatchingPairs

def scan (v : Slots n) : ℤ := v.foldl (fun z c => z + c.1*c.2) 0

structure Baseline (n : Nat) where
  rows : Slots n
  scratch : Slots n
  answer : ℤ

def rescan (s : Baseline n) (p : Batch n) : Baseline n × Output :=
  let (w,q) := group s.scratch p
  let ok := check (lookup s.rows) q
  let changed := ok && !q.isEmpty
  let rows := if changed then accum (· + ·) s.rows q else s.rows
  let z := if changed then scan rows else s.answer
  (⟨rows,w,z⟩,ok,z,z-s.answer,positive z)

def reference (s : Slots n) (p : Batch n) : Slots n × Output :=
  let t := Vector.ofFn fun i => lookup s i + net p i
  let ok := t.all fun c => decide (0 ≤ c.1 ∧ 0 ≤ c.2)
  let u := if ok then t else s
  let z : ℤ := fresh (lookup u)
  (u,ok,z,z-(fresh (lookup s) : ℤ),positive z)

structure Volume where
  records : Nat := 0
  grouped : Nat := 0
  checked : Nat := 0
  installed : Nat := 0
  left : Nat := 0
  right : Nat := 0
  batches : Nat := 0
  changed : Nat := 0
  comparisons : Nat := 0
  deriving Repr

def record (v : Volume) (s : Baseline n) (p : Batch n) (ok : Bool) (next : Slots n) :
    Volume :=
  let q := (group s.scratch p).2
  let good := q.takeWhile fun a => check (lookup s.rows) [a]
  let u := if ok then q else []
  { records := v.records + p.length
    grouped := v.grouped + q.length
    checked := v.checked + good.length + (if ok then 0 else 1)
    installed := v.installed + u.length
    left := v.left + u.countP (fun a => a.2.1 != 0)
    right := v.right + u.countP (fun a => a.2.2 != 0)
    batches := v.batches + 1
    changed := v.changed + (if u.isEmpty then 0 else 1)
    comparisons := v.comparisons + (expand fun i => (lookup next i).1).length *
      (expand fun i => (lookup next i).2).length }

def trial (l u : Bag n) (ps : List (Batch n)) : Except String (Volume × ℤ) := do
  let mut ref := Vector.ofFn (profile l u)
  let rows := countBags l u
  let mut base : Baseline n := ⟨rows,blank n,scan rows⟩
  let a := algebra (lower cross)
  let c := cached (lower cross)
  let mut d := start direct l u
  let mut f := start a l u
  let mut g := start c l u
  let z : ℤ := pairs l u
  unless [base.answer,d.1.index.total,f.1.index.total,g.1.index.total,d.2,f.2,g.2].all
      (· == z) do throw "initialization"
  let mut v : Volume := { comparisons := l.length*u.length }
  for p in ps do
    let (x,out) := reference ref p
    let (y,scanOut) := rescan base p
    let (td,od) := observeStep direct d p
    let (tf,of') := observeStep a f p
    let (tg,og) := observeStep c g p
    unless [scanOut,od,of',og].all (· == out) do throw s!"output after {v.batches+1}"
    unless (List.finRange n).all (fun i =>
      [lookup y.rows i,td.1.input i,tf.1.input i,tg.1.input i].all (· == lookup x i)) do
      throw s!"counts after {v.batches+1}"
    v := record v base p out.1 x
    ref := x
    base := y
    d := td
    f := tf
    g := tg
  return (v,base.answer)


/-- Logical events, including setup. See the tariff in matching-pairs.md. -/
def costs (n l u : Nat) (v : Volume) : List Nat :=
  let setup := 2*n + 7*(l+u) + 2*l + 3*n + 4
  let index := 8*n + 1
  let common := setup + 9*v.records + v.grouped + 6*v.checked +
    5*v.installed + 7*v.batches
  let kept := common + index + 2*v.batches
  [common + 3*n*v.changed,
   kept + 4*v.installed + v.left + 2*v.right,
   kept + 3*n + 10*v.installed,
   kept + 7*n + 13*v.installed]

def alternating (p : Batch n) : List (Batch n) :=
  (List.replicate 16 [p,p.map fun a => (a.1,-a.2)]).flatten

def line (label : String) (l u : Bag n) (ps : List (Batch n)) : Except String String := do
  let (v,z) ← trial l u ps
  let sizes := [v.batches,v.records,v.grouped,v.checked,v.installed,v.left,v.right,v.changed]
  return s!"{label} {sizes} {costs n l.length u.length v} {v.comparisons} {z}"

def report : Except String (List String) := do
  let keys := List.finRange 64
  let one : Batch 64 := [(0,(1,1))]
  let dup : Batch 64 := List.replicate 8 (0,(1,1))
  let cancel : Batch 64 := List.replicate 32 (0,(-1,0)) ++ List.replicate 32 (0,(1,0))
  return [
    ← line "hand" [] [] MatchingPairs.commands,
    ← line "swap" [0] [0,0] ([[(0,(1,-1))],[(0,(1,0))]] : List (Batch 1)),
    ← line "cold" [] [] [one],
    ← line "sparse" [] [] (alternating one),
    ← line "left" [] keys (alternating [(0,(1,0))]),
    ← line "repeat" [] [] (alternating (n := 64) dup),
    ← line "cancel" [] [] (List.replicate 32 cancel),
    ← line "dense" [] [] (alternating (keys.map fun i => (i,(1,1))))]

def display : IO Unit := do
  match report with
  | .error e => throw (IO.userError e)
  | .ok lines => for l in lines do IO.println l

end Examples.MatchingWork
