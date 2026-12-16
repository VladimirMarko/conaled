import Applications.Incremental.Matching.Block
import Examples.PairWork

/-! Compare exact exits and pairs on the same grouped submissions. -/

namespace Examples.BlockWork
open Incremental.Matching Incremental.Matching.Delay Examples.MatchingWork Examples.DelayWork
variable {n : Nat}

def exercise (b : Nat) [NeZero b] (ps : List (Batch n)) : Except String (List Nat) := do
  let d := load false ([] : Bag n) []
  let t := 3*n/4
  let code := Block.compile b t
  let grouped := Pairs.sendGroups d.scratch ps
  let mut z := d
  let mut x := Vector.ofFn (profile ([] : Bag n) [])
  let mut work := 0
  let mut paid := 0
  let mut lost := 0
  let mut extra := 0
  let mut exactCost := 13*n+5+2
  for p in ps, q in grouped do
    let (ref,o) := reference x p
    let a := Block.execute (Block.emit code) code.bound (Pairs.validKey z) 0 0 q
    let k := q.length
    let c := Pairs.visits (Pairs.validKey z) q
    let (state,response) := Block.step code (lower cross) z q
    unless response == o && inspect state ref && state.downstream == o.2.1 &&
        a.1.isSome == o.1 && !state.live do throw "reference"
    work := work + a.2
    paid := paid + k+1
    exactCost := exactCost+9*p.length+k+6*c+10
    if let some direct := a.1 then
      unless direct == decide (k ≤ t) && a.2 == k/b do throw "decision"
      if k != 0 then exactCost := exactCost+5*k+min (4*k) (3*n)+3
    else
      unless a.2 == (c-1)/b do throw "prefix"
      lost := lost+a.2
    extra := extra + 9*p.length+k+6*c
    x := ref
    z := state
  unless 16*b*work ≤ extra do throw "bound"
  return [work,lost,exactCost+work+2*b+2,exactCost+paid]

def compare (name : String) (ps : List (Batch n)) : Except String String := do
  let others ← PairWork.compare name ps
  let a ← exercise 2 ps
  let b ← exercise 4 ps
  let c ← exercise 8 ps
  return s!"{others} {a} {b} {c}"

/-- The same count gives opposite answers at the two last sites.
Failure at the last site still leaves the count unchanged. -/
private theorem boundary :
    let c := Block.compile 4 6
    let test := Block.execute (Block.emit c) c.bound (id : Bool → Bool)
    test 2 1 [] = (some true,1) ∧ test 3 1 [] = (some false,1) ∧
      test 2 1 [true,false] = (none,1) ∧ test 2 1 [true,true] = (some false,2) := by
  decide +kernel

private theorem history (x : World n) (d : Device n) (ok : Correct x d) (ps : List (Batch n)) :
    (Block.process (Block.compile 4 (3*n/4)) (lower cross) d
      (Pairs.sendGroups d.scratch ps)).2 = oracle x ps :=
  (Block.delivered 4 ok ps).2

private theorem bill (d : Device n) (p : Batch n) (r : Nat) (le : p.length ≤ r) :
    64 * (Block.execute (Block.emit (Block.compile 4 (3*n/4))) ((3*n/4)/4)
      (Pairs.validKey d) 0 0 p).2 ≤ 9*r+p.length+6*Pairs.visits (Pairs.validKey d) p := by
  have h := Block.overhead 4 (3*n/4) (Pairs.validKey d) p r le
  rw [← Block.execute_eq] at h
  exact h

def rows := PairWork.runWith compare

def display : IO Unit := do
  match rows with
  | .error msg => throw (IO.userError msg)
  | .ok lines => for s in lines do IO.println s

end Examples.BlockWork
