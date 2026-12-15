import Examples.WordLocalCases
import Applications.Stack.AssemblyCost

/-! Cost observers materialize the array only for cross-checking
and inspecting the exact sessions used in the trial. -/
namespace StackMachine.Wiring.Incremental.Chain
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding Search Rewire

def edgeCost (d : Users) (i : Nat) (x y : Gate) :=
  let a := missing x y
  let b := missing y x
  let out := [a.1,a.2].filterMap id
  let ins := [b.1,b.2].filterMap id
  let e := unlink (unlink d i a.1) i a.2
  let f := link e i b.1
  let r := (out.map (visits d)).sum + (b.1.map (visits e)).getD 0 +
    (b.2.map (visits f)).getD 0
  let cells := (out.map fun k => (PositiveTrie.get d k).length).sum
  (2*r,((out ++ ins).map path).sum,cells,ins.length)

private def probe (s : Compact Weight) (qs : List Nat) : IO (Nat × Nat) := do
  let b := bind s.src.code s.x s.y
  let v := b.fresh bit
  for i in qs do
    unless s.get i == v.get i do throw (IO.userError s!"compact mismatch at {i}")
  Rewire.compare s.view b qs

def trial (n : Nat) (p : Patch) : IO Unit := do
  let d : Source := ⟨n,true,true,false⟩
  let s := loadSource bit d [true] [true]
  let some (a,t) := s.request d p | throw (IO.userError "expected edit")
  let b := bind (d.apply p).code s.x s.y
  let f := Incremental.start bit false b
  let i := d.rank p
  let some (v,es) := install s.view b.plan b.root (.single i)
    | throw (IO.userError "expected single gate")
  let work := Assembly.estimate (d.apply p).code
  let x := d.old p
  let y := (d.apply p).old p
  let qs := [0,1,n+1,n+2,n+3]
  IO.println s!"{n+2} {repr p} compile {Assembly.walk (d.apply p).code} {work.size} {work.visits}"
  let fresh := full f.net
  IO.println s!"fresh {fresh} independent {redirectCost s.users i x y} local {edgeCost s.users i x y}"
  IO.println s!"trace {traceCost v es} {traceCost a.view t} comparisons {(t.map Event.comparisons).sum}"
  IO.println s!"probes {← probe s qs} {← Rewire.compare v b qs} {← probe a qs}"
  for (l,r) in [([false],[true]),([true],[false])] do
    let u := (rebind bit a l r).1
    let z := (rebind bit s l r).1
    let checks ← Rewire.compare (change bit v l r).1 {b with left := l,right := r} qs
    let got ← probe u qs
    unless checks == got do throw (IO.userError "different visit counts")
    IO.println s!"{l} {r} probes {← probe z qs} {got}"
    IO.println s!"activation {activation f l r} {activation v l r} {activation a.view l r}"

def trials : IO Unit := do
  for n in [0,511] do
    for p in [Patch.first true false,.first false false,.last true,.first true true] do
      trial n p

end StackMachine.Wiring.Incremental.Chain
