import Examples.WordSparseCases
import Refresh

namespace SparseTrial
open StackMachine.Wiring Applications.Parallel.PrefixDAG Sparse Slots Search.PositiveTrie
open SquareKit.Author ScopedSharing ScopedSharing.Fast LookupTrial RefreshTrial

def path (i : Nat) := depth (binary i)

def readPath : Port n → Nat
  | .gate j => path j.val
  | _ => 0

def inputs (c : Gate) := [source c.left,source c.right].filterMap id

def visits (d : Users) (i : Nat) := (probe d.1 (binary i) d.2).2

def setup (g : Graph) :=
  let arcs := g.toList.flatMap inputs
  let (_,reads) := g.toList.foldl (fun (d,total) c =>
    let e := link d c.rank (source c.left)
    (register d c,total + ((source c.left).map (visits d)).getD 0 +
      ((source c.right).map (visits e)).getD 0)) (empty [],0)
  let writes := (arcs.map path).sum
  let loads := (g.toList.map fun (c : Gate) => readPath c.left + readPath c.right).sum
  (arcs.length,reads,writes,loads,((List.range g.size).map path).sum)

def planned (d : Users) (n : Nat) (l r : Bool) :=
  let z := plan d n l r
  let keys := (if l then [0] else []) ++ (if r then [1] else []) ++ z.gates.map (· + 2)
  (z.gates.length,z.comparisons,(keys.map (visits d)).sum,
    (keys.map fun k => (get d k).length).sum)

def trace (g : Graph) (d : Users) (v : Index) (es : List Event) (roots : List Nat)
    (pendingCost : Nat) (dynamic : Bool) :=
  let reads := (es.map fun e =>
    let c := g[e.gate]?
    path e.gate + ((c.map fun x => readPath x.left + readPath x.right).getD 0)).sum
  let dirty := (es.filter Event.changed).map Event.gate
  let keys := if dynamic then roots ++ dirty.map (· + 2) else []
  let arithmetic := (es.map fun e => ((v.table[e.gate]?).map fun c => digits c.data).getD 0).sum
  (es.length,dirty.length,reads,(dirty.map path).sum,arithmetic,
    (keys.map (visits d)).sum,(keys.map fun k => (get d k).length).sum,
    pendingCost + (es.map Event.comparisons).sum)

/-- Charge only width loads on the taken path, using the fresh array
as an independent address oracle for the checked sparse lookup. -/
def widthReads (v : Index) : Nat → {k : Nat} → Port k → Nat → Nat
  | fuel+1, _, .gate j, i =>
    match v.table[j.val]? with
    | none => 0
    | some c =>
      let w := (read v.cached v.table c.left).width
      readPath c.left + if i < w then widthReads v fuel c.left i
        else widthReads v fuel c.right (i-w)
  | _, _, _, _ => 0

def test (c : BinaryCode) (x y : Word) (edits : List (Word × Word)) : IO Unit := do
  let b := Rebinding.bind c x y
  let mut dyn := Incremental.start bit false b
  let mut stat := Incremental.start bit true b
  let mut prev := b.fresh bit
  let g := dyn.net
  let d := directory g
  let planFor := planned d g.size
  IO.println s!"{g.size} setup {setup g} plans {planFor true false} {planFor false true} {planFor true true}"
  for (l,r) in edits do
    let fresh := prepare bit b.plan b.root l r
    let (forward,scans,changes) := rebind bit b.plan b.root prev l r
    let (u,ds,dc) := Incremental.change bit dyn l r
    let (v,ss,sc) := Incremental.change bit stat l r
    let roots := (if changed dyn.left u.left then [0] else []) ++
      (if changed dyn.right u.right then [1] else [])
    let weights := fun m : Pair => (m.width,m.total.toAdd)
    unless [u.info,v.info,forward.info].all (fun m => weights m == weights fresh.info) do
      throw (IO.userError "measure mismatch")
    let mut gates := 0
    let mut reads := 0
    for i in points do
      let ref := fresh.get i
      unless u.get i == ref && v.get i == ref && dyn.get i == prev.get i &&
          stat.get i == prev.get i do throw (IO.userError s!"lookup mismatch {i}")
      gates := gates + ref.2
      reads := reads + readPath fresh.root +
        if i < fresh.info.width then widthReads fresh fresh.n fresh.root i else 0
    let a := trace g d fresh ds roots dc true
    let z := trace g d fresh ss roots sc false
    IO.println s!"{(scans,changes)} dynamic {a} static {z} queries {(gates,reads)}"
    prev := fresh
    dyn := u
    stat := v

#eval show IO Unit from do
  for c in [emitFast 16,emit false 16 nested] do
    test c [false] [true] [([false],[true]),([true],[true]),([true],[false]),
      ([],[true]),([false],[true]),([false,true],[true]),([true,false],[true])]
  test (pairCall (chain 16) (secondArg binarySig)) [true] [true] [([true],[false])]
  test (pairCall (chain 512) (secondArg binarySig)) [true] [true] [([true],[false])]
  test share [true] [false] [([false],[true]),([false],[false])]

end SparseTrial
