import Examples.WordSplit
import Examples.WordPendingWork

/-! Replay the same ordered gate changes and inspect search paths in the
map retained by the split scheduler. -/
namespace StackMachine.Wiring.Incremental.Chain.Joined.SplitWork
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding Search Frontier

/-- Inspect the actual balanced tree only in this cost probe.
Count the terminal leaf on a miss. No address-width-dependent scan. -/
def path (x : Option Nat) : Std.DTreeMap.Internal.Impl Nat (fun _ => Unit) → Nat
  | .leaf => 1
  | .inner _ k _ l r => match x with
    | none => 1 + path x l
    | some i => if i < k then 1 + path x l
                else if k < i then 1 + path x r else 1

def measure (d : Reverse.Index) (q : List Nat) (events : List Event) :
    Except String (List Nat) := do
  let old ← meter d q events
  let mut tree := Split.beginWith q
  let mut heads := 0
  let mut starts := 0
  let mut mins := 0
  let mut erases := 0
  let mut inserts := 0
  let mut overlap := 0
  let mut peak := 0
  let mut peakBoth := q.length
  for e in events do
    mins := mins + path none tree.later.inner.inner
    let some (i,u) := Split.pop tree | throw "missing minimum"
    unless i == e.gate do throw "rank"
    if !tree.front.isEmpty && !tree.later.isEmpty then starts := starts+1
    if u.later.size < tree.later.size then
      erases := erases + path (some i) tree.later.inner.inner
      if tree.front.head? == some i then overlap := overlap+1
    tree := u
    for x in active d (i+2) e.changed do
      if tree.front.head? == some x then heads := heads+1
      else inserts := inserts + path (some x) tree.later.inner.inner
      tree := Split.add x tree
      peak := max peak tree.later.size
      peakBoth := max peakBoth (tree.later.size + tree.front.length)
  unless (Split.pop tree).isNone do throw "leftover"
  return old ++ [heads,starts,mins+1,erases,inserts,overlap,peak,peakBoth]

def weave (n : Nat) : (k : Nat) → Network (n+k)
  | 0 => fans n
  | k+1 =>
    if h : k < n then
      let j := if k%2 = 0 then k/2 else n-1-k/2
      let p := Port.gate (⟨j,by dsimp [j]; split <;> omega⟩ : Fin (n+k))
      .push (weave n k) p p
    else .push (weave n k) .one .one

def checkGraph {Q : Type} (start : List Nat → Q) (pop : Q → Option (Nat × Q))
    (push : Q → List Nat → Q) (probe : Reverse.Index → List Nat → List Event → Except String (List Nat))
    {n : Nat} (net : Network n) (expected : List (Nat × Bool))
    (swap : Bool := false) : Except String (List Nat) := do
  let g := graph net
  let d := Reverse.build g
  let l := measureOf bit [true]
  let r := measureOf bit [false]
  let t := load (seeds l (if swap then r else l)) net
  let seed := seeds r (if swap then l else r)
  let z := together d true true
  let read := fun i => g[i]?
  let a := Reader.run read seed (Reverse.users d) n t z.queue
  let b := FrontierRun.run pop push read seed (Reverse.users d) n t (start z.queue)
  unless Reader.visits a.2 == b.2 && b.2 == expected do throw "layers"
  let fresh := load seed net
  for j in List.range n do
    if changed (PositiveTrie.get b.1 j) (PositiveTrie.get a.1 j) ||
      changed (PositiveTrie.get b.1 j) (PositiveTrie.get fresh j) then throw "store"
  probe d z.queue a.2

def onGraph {n : Nat} (net : Network n) (expected : List (Nat × Bool))
    (swap : Bool := false) :=
  checkGraph Split.beginWith Split.pop Split.pushAll measure net expected swap

def asLayers (n : Nat) (shape : Nat) (swap : Bool := false) : Except String (List Nat) := do
  let net := if shape = 0 then layer n n else if shape = 1 then reversedLayer n n else weave n n
  let expected := if swap then (List.range n).map (·,false)
                  else (List.range (n+n)).map (·,true)
  onGraph net expected swap

def overlap : Network 4 :=
  .push (.push (fans 2) (.gate 0) (.input 0)) (.gate 0) (.gate 1)

private theorem crossing (x y : Measure Weight) :
    let g := graph overlap
    let d := Reverse.build g
    let q := (together d true true).queue
    let u := Split.run (fun i => g[i]?) (seeds y y) (Reverse.users d)
      4 (load (seeds x x) overlap) (Split.beginWith q)
    Sorted (u.2.map Prod.fst) := by
  apply Split.ordered _ _ _ (ranked overlap) (Reverse.build_spec _)
  rw [together_eq]
  exact Reader.sorted _ _ _

private theorem old_lookup (n : Nat) (es : List Action) (i : Nat) :
    let d : Source := ⟨n,true,true,false⟩
    let u := es.foldl follow (d,[true],[true])
    let s := es.foldl (applySplit bit) (install rankedRoute bit d [true] [true])
    (s.view (PositiveTrie.empty [])).get i = ((bind u.1.code u.2.1 u.2.2).fresh bit).get i := by
  simp only [applySplit_eq]
  exact (observed bit _ _ _ _ _).2

def asChain (n : Nat) : Except String (List (List Nat)) := do
  let a : Source := ⟨n,true,true,false⟩
  let s := install rankedRoute bit a [true] [true]
  let t := applySplit bit s (.patch a (.first false false))
  let get := fun d => ((d : Device Weight Reverse.Index).view (PositiveTrie.empty [])).get 0
  let mut rows := []
  for d in [s,t] do
    for y in [[true],[false]] do
      let (b,es,c) := update bit d [false] y
      let (v,vs) := feedSplit bit d [false] y
      unless Reader.visits es == vs && get b == get v do throw "chain"
      for j in List.range (d.src.middle+2) do
        if changed (PositiveTrie.get b.table j) (PositiveTrie.get v.table j) then throw "chain store"
      let row ← measure d.index c.queue es
      rows := row :: rows
  unless (get (feedSplit bit s [false] [true]).1).1 == some false &&
    (get (feedSplit bit t [false] [true]).1).1 == some true do throw "stale"
  return rows.reverse

def prices : Except String (List (List Nat)) := do
  let mut z := []
  for m in [1,8,65,513] do
    for f in [0,1,2] do
      z := (← asLayers m f) :: z
  return z.reverse ++ [← asLayers 513 0 true, ← onGraph overlap ((List.range 4).map (·,true))] ++ (← asChain 511)

def showSplit : IO Unit := do
  match prices with
  | .ok rows => for row in rows do IO.println s!"{row}"
  | .error e => throw (IO.userError e)

end StackMachine.Wiring.Incremental.Chain.Joined.SplitWork
