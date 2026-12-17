import Applications.Matroid.PivotScan
import Applications.Memoization.Stencil

/-! Identical pure kernels for interpreted and native runs. Input vectors,
index lists and expected observations are supplied before the timer. -/
set_option autoImplicit false
set_option warningAsError true
open Applications.Matroid Applications.Memoization

@[noinline] def pivot (r : Nat) (project store : Bool) (columns : Vector (Vector (Fin 2) r) r)
    (xs : List (Fin r)) (expected : List (Fin r × Fin r)) : Bool :=
  let v := fun i => (columns.get i).get
  let result := if store then
      if project then PivotScan.trace (· * ·) v .projected xs
      else PivotScan.vectorTrace (· * ·) v xs
    else PivotScan.trace (· * ·) v .composed xs
  result == expected

@[noinline] def stencil (r : Nat) (store : Bool) (x : Vector UInt64 r)
    (next : Vector (Fin r) r) (depth : Nat) (xs : List (Fin r)) (expected : List UInt64) : Bool :=
  let result := if store then
      let t := Stencil.stored (· + ·) next.get x.get depth
      xs.map t.get
    else xs.map (Stencil.composed (· + ·) next.get x.get depth)
  result == expected

def timeBoth (name : String) (size : Nat) (run : Bool → Bool) : IO Unit := do
  for trial in [:6] do
    for store in [trial % 2 == 0, trial % 2 != 0] do
      let start ← IO.monoNanosNow
      let ok := run store
      let stop ← IO.monoNanosNow
      unless ok do throw (IO.userError s!"output mismatch at {name} {size}")
      IO.println s!"{name},{size},{store},{trial},{stop-start}"
      (← IO.getStdout).flush

def main : IO Unit := do
  for r in [4,6,8,10] do
    let columns : Vector (Vector (Fin 2) r) r :=
      Vector.ofFn fun i => Vector.ofFn fun j => if i = j then 1 else 0
    let labels := List.finRange r
    let expected := labels.map fun i => (i,i)
    timeBoth "pivot" r (fun store => pivot r false store columns labels expected)
    if r ≤ 6 then
      timeBoth "projected" r (fun store => pivot r true store columns labels expected)
  let r := 1024
  let input : Vector UInt64 r := Vector.ofFn fun i => i.val.toUInt64 + 1
  let next : Vector (Fin r) r := Vector.ofFn fun i => ⟨(i.val+1) % r, Nat.mod_lt _ (by decide)⟩
  for depth in [1,6,10] do
    for dense in [false,true] do
      let indices := if dense then List.finRange r else [0]
      let expected := indices.map (Stencil.stored (· + ·) next.get input.get depth).get
      timeBoth (if dense then "dense" else "sparse") depth
        (fun store => stencil r store input next depth indices expected)
