import Query
import Examples.WordRefresh

namespace Ordered
open StackMachine.Wiring Applications.Parallel.PrefixDAG.Slots

def weight (_ : Bool) : Weight := 1

def oracle (swap : Bool) (k i : Nat) : Option Bool :=
  let block := 3*k+1
  let offset := i % block
  if i ≥ block*k then none
  else if swap then some (decide (offset = 0 ∨ (offset-1)%3 = 0))
  else some (decide (offset = 3*k ∨ offset%3 = 2))

def stats (s : State) :=
  let keys := s.entries.map fun e => e.args.length
  (s.plan.count,keys.length,s.hits,s.scans,s.cells,s.captured,keys.sum,keys.max?.getD 0)

def trial (n : Nat) (swap : Bool) : IO Unit := do
  let k := 2^n
  let block := 3*k+1
  let width := block*k
  let w := built.1.plan
  let r := built.2
  let v := prepare weight w r [false] [true]
  let layout := Layout.make w r
  unless v.info.width == width && w.count == 2*n+3 &&
    built.1.entries.length == 2*n+7 && built.1.hits == 2*n+1 do
    throw (IO.userError "size")
  let bits := v.table.foldl (fun s row => s + row.data.width.log2 + 1) 0
  IO.println s!"stats {stats built.1} width {width} bits {bits}"
  let positions := [0,1,2,3,k+1,block-2,block-1,block,block+1,width/2,width-2,width-1,width,width+1]
  for i in positions do
    let p := v.get i
    let a := Layout.lookup [false] [true] layout none i
    let b := Layout.lookup [true] [false] layout a.2.2 i
    unless p.1 == oracle swap k i && (a.1,a.2.1) == p && b.1 == p.1.map (!·) && b.2.1 == 0 do
      throw (IO.userError s!"query {i}")
    IO.println s!"at {i} {p}"
  for (x,y) in [([true],[false]),([],[]),([],[true]),([false],[]),([false,false],[true])] do
    let u := rebind weight w r v x y
    let fresh := prepare weight w r x y
    let m := fresh.info.width
    for i in [0,1,m/2,m-1,m] do
      unless u.1.get i == fresh.get i do throw (IO.userError "rebind")
    IO.println s!"change {x.length} {y.length} {m} {u.2}"
