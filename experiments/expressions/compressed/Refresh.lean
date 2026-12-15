import Examples.WordRefreshCases
import Probe

namespace RefreshTrial
open StackMachine.Wiring Applications.Parallel.PrefixDAG Slots
open SquareKit.Author ScopedSharing ScopedSharing.Fast LookupTrial

abbrev Index := View Bool Weight

def digits (m : Pair) := bits m.width + bits m.total.toAdd

def footprint (t : Table Weight) := t.foldl (fun k row => k + digits row.data) 0

/-- Count right comparisons, rebuilt rows and addition output bits
independently on the old and freshly prepared tables. -/
def compareRows (old fresh : Index) : Nat × Nat × Nat :=
  fresh.table.foldl (fun (right,k,cost) row =>
    let same := fun (p : Port row.rank) =>
      Same (read old.cached old.table p) (read fresh.cached fresh.table p)
    if same row.left then
      if same row.right then (right+1,k,cost)
      else (right+1,k+1,cost+digits row.data)
    else (right,k+1,cost+digits row.data)) (0,0,0)

def points :=
  let n := extent 16 16
  let m := extent 16 15
  [0,1,m-1,m,m+1,2*m,2*m+1,2*m+2,2^64,n/2,n-1,n,n+1]

def test (c : BinaryCode) (start : Word × Word) (changes : List (Word × Word)) : IO Unit := do
  let (w,r,_) := build c [] ()
  let layout := Layout.make w r
  let mut old := prepare bit w r start.1 start.2
  IO.println s!"gates {w.count}, slot bits {footprint layout.table}, initial bits {footprint old.table}"
  for (x,y) in changes do
    let fresh := prepare bit w r x y
    let (v,scans,changed) := rebind bit w r old x y
    let (rights,k,cost) := if scans == 0 then (0,0,0) else compareRows old fresh
    let info := layout.info (measureOf bit x) (measureOf bit y)
    unless k == changed && [v.info,info].all (fun a =>
        a.width == fresh.info.width && a.total == fresh.info.total) do
      throw (IO.userError "refresh mismatch")
    let mut memo : Layout.Memo := none
    let mut visits := 0
    let mut cached := 0
    for i in points do
      let ref := fresh.get i
      let u := layout.route (Layout.ask x y i)
      unless v.get i == ref && (fetch (seeds x y) u.1,u.2) == ref do
        throw (IO.userError s!"route mismatch at {i}")
      visits := visits + ref.2
      for _ in [:5] do
        let t := Layout.lookup x y layout memo i
        unless t.1 == ref.1 do throw (IO.userError "memo mismatch")
        cached := cached + t.2.1
        memo := t.2.2
    IO.println s!"{(scans,rights,changed,cost,footprint fresh.table,visits,cached)}"
    old := v

def chain : Nat → BinaryCode
  | 0 => firstArg binarySig
  | n+1 => pairCall (chain n) (firstArg binarySig)

#eval show IO Unit from do
  for c in [emitFast 16,emit false 16 nested] do
    test c ([false],[true]) [([false],[true]),([true],[true]),([true],[false]),
      ([],[true]),([false],[true]),([false,true],[true]),([true,false],[true])]
  test (pairCall (chain 16) (secondArg binarySig)) ([true],[true]) [([true],[false])]

end RefreshTrial
