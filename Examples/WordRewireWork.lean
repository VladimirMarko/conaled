import Examples.WordRewireCases

/-! Observe the directory actually installed, including the order of
notifications. Counting traversals are separate from the edit. -/
namespace StackMachine.Wiring.Incremental.Rewire
open Applications.Parallel.PrefixDAG Sparse Slots SquareKit.Author Rebinding Search

def chain (first : BinaryCode) : Nat → BinaryCode
  | 0 => first
  | n+1 => pairCall (chain first n) (firstArg binarySig)

def program (n : Nat) (first : BinaryCode) (last : Bool) :=
  pairCall (chain first n) (if last then firstArg binarySig else secondArg binarySig)

open Search.PositiveTrie

private def nodes {A : Type} : BinaryTree A → Nat
  | .nil => 0
  | .node _ l r => 1 + nodes l + nodes r

def path (k : Nat) := depth (binary k)

def readPath : Port n → Nat
  | .gate j => path j.val
  | _ => 0

def sources (c : Gate) := [source c.left,source c.right].filterMap id

def visits {A : Type} (d : PositiveTrie.Table A) (i : Nat) := (probe d.1 (binary i) d.2).2

def registration (d : Users) (c : Gate) :=
  let e := link d c.rank (source c.left)
  let reads := ((source c.left).map (visits d)).getD 0 +
    ((source c.right).map (visits e)).getD 0
  (reads,((sources c).map path).sum)

def full (g : Graph) :=
  let (d,r,w) := g.foldl (fun (d,r,w) c =>
    let u := registration d c
    (register d c,r+u.1,w+u.2)) (empty [],0,0)
  let store := g.foldl (fun (t,r,w) (c : Gate) =>
    (PositiveTrie.set t c.rank (),r + readPath c.left + readPath c.right + visits t c.rank,
      w + path c.rank)) (empty (),0,0)
  (nodes d.2,2*r,w,store.2)

def redirectCost (d : Users) (i : Nat) (x y : Gate) :=
  let keys := (sources x).eraseDups
  let e := detach d i x
  let u := registration e y
  let cells := (keys.map fun k => (get d k).length).sum
  (2*((keys.map (visits d)).sum + u.1),(keys.map path).sum + u.2,cells)

abbrev State := Session Bool Weight

def traceCost (s : State) (es : List Event) :=
  let loads := (es.map fun e =>
    let v := s.net[e.gate]?
    path e.gate + ((v.map fun c => readPath c.left + readPath c.right).getD 0)).sum
  let writes := ((es.filter Event.changed).map fun e => path e.gate).sum
  (es.length,(es.filter Event.changed).length,loads+writes,writes)

def activation (s : State) (x y : List Bool) :=
  let (z,es,count) := change bit s x y
  let root := (if changed s.left z.left then [0] else []) ++
    (if changed s.right z.right then [1] else [])
  let keys := root ++ (es.filter Event.changed).map (fun (ev : Event) => ev.gate + 2)
  let cost := match s.policy with
    | .static .. => (0,0)
    | .dynamic d => ((keys.map (visits d)).sum,(keys.map fun k => (get d k).length).sum)
  (count,count+(es.map Event.comparisons).sum,cost,traceCost z es)

def widthReads (s : State) : Nat → {k : Nat} → Port k → Nat → Nat
  | fuel+1, _, .gate j, i =>
    match s.net[j.val]? with
    | none => 0
    | some c =>
      let w := (Sparse.value (seeds s.left s.right) s.table c.left).width
      readPath c.left + if i < w then widthReads s fuel c.left i
        else widthReads s fuel c.right (i-w)
  | _, _, _, _ => 0

def compare (s : State) (b : Binding Bool) (ps : List Nat) : IO (Nat × Nat) := do
  let v := b.fresh bit
  unless s.info.width == v.info.width && s.info.total == v.info.total do
    throw (IO.userError "root mismatch")
  let mut reads := 0
  let mut loads := 0
  let root := pin s.net.size s.root
  for i in ps do
    let ans := s.get i
    unless ans == v.get i do throw (IO.userError s!"lookup mismatch at {i}")
    reads := reads + ans.2
    loads := loads + readPath root + if i < s.info.width then widthReads s s.net.size root i else 0
  return (reads,loads)

def test (n : Nat) (late : Bool) : IO Unit := do
  let old := bind (program n twiceLeft false) [true] [true]
  let s := Incremental.start bit false old
  let b := bind (if late then program n twiceLeft true else program n both false) [true] [true]
  let f := Incremental.start bit false b
  let i := if late then n+1 else 0
  let some (v,es) := install s b.plan b.root (.single i) | throw (IO.userError "not one gate")
  let some (w,ps) := install s b.plan b.root (.fromRank i) | throw (IO.userError "prefix")
  let .dynamic d := s.policy | throw (IO.userError "no old edges")
  let .dynamic e := v.policy | throw (IO.userError "no new edges")
  let some x := s.net[i]? | throw (IO.userError "old row missing")
  let some y := v.net[i]? | throw (IO.userError "new row missing")
  let qs := [0,1,n+1,n+2,n+3]
  IO.println s!"{s.net.size} rank {i} fresh {full f.net} redirect {redirectCost d i x y}"
  IO.println s!"directory {nodes d.2} to {nodes e.2} single {traceCost v es} suffix {traceCost w ps}"
  IO.println s!"visits {← compare s old qs} {← compare v b qs} {← compare w b qs}"
  for (l,r) in [([false],[true]),([true],[false])] do
    let fresh := {b with left := l, right := r}
    let u := (change bit v l r).1
    let a ← compare u fresh qs
    let z ← compare (change bit w l r).1 fresh qs
    let o ← compare (change bit s l r).1 {old with left := l,right := r} qs
    IO.println s!"slot {l} {r} visits {(a,z,o)} patched {activation v l r} fresh {activation f l r}"
  unless (compileEdit s (program n both true) (.single i)).isNone do
    throw (IO.userError "second changed row accepted")

end StackMachine.Wiring.Incremental.Rewire
