import Examples.WordRoutes
import Examples.WordLocalWork

/-! Compare persistent histories. Tree inspection is confined to the observer. -/
namespace StackMachine.Wiring.Incremental.Chain
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding Search Rewire
variable {D M : Type} [Monoid M] [DecidableEq M]

private abbrev Inner := Std.DTreeMap.Internal.Impl Nat (fun _ => Unit)

/-- Count only the pinned key-search comparisons. Erase may also join subtrees. -/
private def comparisons (i : Nat) : Inner → Nat
  | .leaf => 0
  | .inner _ k _ l r =>
    1 + match Ord.compare k i with
      | .lt => comparisons i l
      | .gt => comparisons i r
      | .eq => 0

def countPath (s : Reverse.Index) (i : Nat) (p : Option Nat) :=
  match p with
  | none => 0
  | some k => comparisons i (PositiveTrie.get s k).inner.inner

def buildWork (g : Graph) :=
  let z := g.foldl (fun (d,w) c =>
    let l := source c.left
    let r := source c.right
    let e := Reverse.add d c.rank l
    (Reverse.add e c.rank r,w + countPath d c.rank l + countPath e c.rank r))
    (PositiveTrie.empty ∅,0)
  z.2

def treeWork (d : Reverse.Index) (i : Nat) (a b : Gate) :=
  let out := missing a b
  let ins := missing b a
  let d₁ := Reverse.remove d i out.1
  let d₂ := Reverse.remove d₁ i out.2
  let d₃ := Reverse.add d₂ i ins.1
  countPath d i out.1 + countPath d₁ i out.2 + countPath d₂ i ins.1 + countPath d₃ i ins.2

def probe (n cycles : Nat) : Except String (List Nat) := do
  let d : Source := ⟨n,true,true,false⟩
  let orig := loadSource bit d [true] [true]
  let init := install rankedRoute bit d [true] [true]
  let pureD := install directRoute bit d [true] [true]
  let mut s := orig
  let mut t := init
  let mut v := pureD
  let mut scans := 0
  let mut paths := 0
  for p in (List.replicate cycles [Patch.first false false,.first true true]).flatten do
    let i := s.src.rank p
    let a := s.src.old p
    let b := (s.src.apply p).old p
    let u := missing a b
    paths := paths + treeWork t.index i a b
    for k in [u.1,u.2].filterMap id do
      scans := scans + (PositiveTrie.get s.users k).length
    let m := s.edit p
    let q := modify rankedRoute t p
    let z := modify directRoute v p
    unless Reader.visits m.2 == [(0,false)] && Reader.visits q.2 == Reader.visits m.2 &&
        Reader.visits z.2 == Reader.visits m.2 do throw "unexpected gate"
    s := m.1
    t := q.1
    v := z.1
  let (r,es,c) := rebind bit s [false] [true]
  let (rt,et,ct) := refresh rankedRoute bit t [false] [true]
  let (rv,ev,cv) := refresh directRoute bit v [false] [true]
  unless Reader.visits es == Reader.visits et && Reader.visits es == Reader.visits ev &&
      es.length == n+2 && es.all Event.changed do throw "bad propagation"
  for k in [0,1,n+1,n+2,n+3] do
    let w := r.get k
    unless w == (rt.view (PositiveTrie.empty [])).get k &&
        w == (rv.view (PositiveTrie.empty [])).get k do throw "wrong lookup"
    unless orig.get k == (init.view (PositiveTrie.empty [])).get k &&
        orig.get k == (pureD.view (PositiveTrie.empty [])).get k do throw "old lookup"
  return [n+2,cycles,scans,buildWork (graph d.network),paths,c,c+(es.map Event.comparisons).sum,
    ct,ct+(et.map Event.comparisons).sum,cv,cv+(ev.map Event.comparisons).sum]

def branch (n : Nat) (p : Patch) (x y : List Bool) : Except String (List Nat) := do
  let d : Source := ⟨n,true,true,false⟩
  let s := loadSource bit d [true] [true]
  let t := install rankedRoute bit d [true] [true]
  let v := install directRoute bit d [true] [true]
  let (a,fa) := s.edit p
  let (b,fb) := modify rankedRoute t p
  let (c,fc) := modify directRoute v p
  let (r,es,j) := rebind bit a x y
  let (u,et,k) := refresh rankedRoute bit b x y
  let (w,ev,l) := refresh directRoute bit c x y
  let ds := dispatch rankedRoute bit b (.patch d (.last true))
  let dc := dispatch directRoute bit c (.patch d (.last true))
  unless ds.src == dc.src && ds.src == (if d = b.src then b.src.apply (.last true) else b.src) do
    throw "stale patch"
  unless Reader.visits fa == [(d.rank p,false)] do throw "unexpected measure change"
  unless Reader.visits fa == Reader.visits fb && Reader.visits fa == Reader.visits fc &&
      Reader.visits es == Reader.visits et && Reader.visits es == Reader.visits ev &&
      k == l && et.map Event.comparisons == ev.map Event.comparisons do throw "event mismatch"
  let (old,eo,_) := rebind bit s x y
  let (past,ep,_) := refresh rankedRoute bit t x y
  let (prior,eqs,_) := refresh directRoute bit v x y
  unless Reader.visits eo == Reader.visits ep && Reader.visits eo == Reader.visits eqs do
    throw "old trace"
  for z in [0,1,n+1,n+2,n+3] do
    unless r.get z == (u.view (PositiveTrie.empty [])).get z &&
        r.get z == (w.view (PositiveTrie.empty [])).get z &&
        old.get z == (past.view (PositiveTrie.empty [])).get z &&
        old.get z == (prior.view (PositiveTrie.empty [])).get z do throw "bad old/new version"
  let keys := (if changed a.left r.left then [0] else []) ++
    (if changed a.right r.right then [1] else []) ++
    (es.filter Event.changed).map (fun e => e.gate+2)
  let (reads,writes,scans,adds) := edgeCost s.users (d.rank p) (d.old p) ((d.apply p).old p)
  let comparisons := treeWork t.index (d.rank p) (d.old p) ((d.apply p).old p)
  let list := (keys.map fun key => (PositiveTrie.get a.users key).length).sum
  let tree := (keys.map fun key => (Reverse.users b.index key).length).sum
  let visits := (keys.map (Rewire.visits b.index)).sum
  unless visits == (keys.map (Rewire.visits a.users)).sum do throw "outer paths"
  return [n+2,reads,writes,scans,adds,comparisons,es.length,(es.filter Event.changed).length,
    visits,list,tree,j+(es.map Event.comparisons).sum,k+(et.map Event.comparisons).sum]

def inventory (n : Nat) : List Nat :=
  let d : Source := ⟨n,true,true,false⟩
  let g := graph d.network
  let keys := List.range (n+4)
  let u := directory g
  let v := Reverse.build g
  let (nodes,reads,writes,_) := Rewire.full g
  let sizes := keys.map fun k => (PositiveTrie.get v k).size
  [n+2,reads,writes,nodes,(keys.map fun k => (PositiveTrie.get u k).length).sum,
    sizes.sum,(sizes.filter (· == 1)).length,buildWork g]

def middle (n : Nat) :=
  let g : Graph := ((List.range n).map fun i => (⟨i,.input 0,.input 1⟩ : Gate)).toArray
  let d := Reverse.build g
  let e := directory g
  let j := n/2
  let prev : Gate := ⟨j,.input 0,.input 1⟩
  let next : Gate := ⟨j,.input 1,.input 1⟩
  let t := Reverse.adjust d j prev next
  let start := Reader.start (Reverse.users d) true true
  let q := pending e true true
  (treeWork d j prev next,(Reverse.users t 0).length,(Reverse.users t 0).contains j,
    start.1 == q.1,start.2,q.2)

def order (r : Route D) :=
  let s := install r bit ⟨0,true,false,false⟩ [true] [false]
  let (t,es) := modify r s (.first false true)
  let get := fun a : Device Weight D => (a.view (PositiveTrie.empty [])).get 0
  (get s,get t,es.map Event.changed)

private theorem lookup_only :
    order rankedRoute = ((some true,2),(some false,2),[false]) ∧
    order directRoute = order rankedRoute := by decide +kernel

private theorem retained_answer (μ : Bool → M) (a : Source) (x y : List Bool)
    (es : List Action) (i : Nat) :
    let obs := fun {D} (r : Route D) =>
      ((es.foldl (dispatch r μ) (install r μ a x y)).view (PositiveTrie.empty [])).get i
    obs rankedRoute = obs directRoute :=
  (after_edits ranked_sound μ a x y es i).2.2.trans
    (after_edits direct_sound μ a x y es i).2.2.symm

private theorem single_bucket (b : Reverse.Bucket) :
    (notify [] b.keys).2 = b.size - 1 := Reverse.notification_cost b

def display : IO Unit := do
  for n in [0,511] do IO.println s!"inventory {inventory n}"
  for (p,x,y) in [(Patch.first false false,true,false),(.first false false,false,true),
      (.first true false,false,true),(.last true,false,true),(.first true true,false,true)] do
    match branch 511 p [x] [y] with
    | .ok v => IO.println s!"{repr p} {x} {y} {v}"
    | .error e => throw (IO.userError e)
  for n in [31,513] do IO.println s!"middle {n} {middle n}"
  for (n,r) in [(511,1),(511,32),(0,2)] do
    match probe n r with
    | .ok v => IO.println s!"cycle {v}"
    | .error e => throw (IO.userError e)

end StackMachine.Wiring.Incremental.Chain
