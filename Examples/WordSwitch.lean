import Examples.WordSplitWork
import Applications.Parallel.PrefixAdaptive

/-! Replay the delayed rear, immediate split and adaptive queue on identical
notifications. Inspect map paths only in the charge probe. -/

namespace StackMachine.Wiring.Incremental.Chain.Joined.SwitchWork
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding Search Frontier

def size : Adaptive.Queue → Nat
  | .rear r => r.front.length+r.rear.length
  | .tree q => q.body.front.length + q.body.later.size

def valid : Adaptive.Queue → Bool
  | .rear _ => true
  | .tree q => q.low == q.body.later.minKey?

def trace (immediate : Bool) (d : Reverse.Index) (q : List Nat) (events : List Event) :
    Except String (List Nat) := do
  let mut queue := if immediate then Adaptive.immediate q else Adaptive.start q
  let mut order := 0
  let mut tests := 0
  let mut cheap := 0
  let mut reversal := 0
  let mut copy := 0
  let mut switched := 0
  let mut keys := 0
  let mut drop := 0
  let mut ins := 0
  let mut refresh := 0
  let mut peak := q.length
  let mut merges := 0
  let mut count := 0
  for e in events do
    let some (i,u) := Adaptive.pop queue | throw "missing minimum"
    unless i == e.gate && valid u do throw "minimum"
    match queue,u with
    | .rear r,_ =>
      if r.front.isEmpty then reversal := reversal+r.rear.length
    | .tree t,.tree w =>
      if !t.body.front.isEmpty && t.low.isSome then keys := keys+1
      keys := keys+1
      if t.low == some i then
        if t.body.front.head? == some i then merges := merges+1
        drop := drop + SplitWork.path (some i) t.body.later.inner.inner
        refresh := refresh + SplitWork.path none w.body.later.inner.inner
    | _,_ => throw "reversion"
    queue := u
    for x in active d (i+2) e.changed do
      count := count+1
      let next := Adaptive.add x queue
      match queue,next with
      | .rear r,.rear _ =>
        order := order+1
        if x ≤ r.cap then order := order+2
        tests := tests+1
        if !r.front.isEmpty then tests := tests+1
        if !(r.front.head?.any (x ≤ ·)) then tests := tests+1
        if r.front.head? != some x then cheap := cheap+1
      | .rear r,.tree _ =>
        order := order+3
        switched := count
        if !r.rear.isEmpty then
          reversal := reversal+r.rear.length
          copy := copy+r.front.length
        let t := Adaptive.converted r
        keys := keys+2
        if t.body.front.head? != some x then
          ins := ins + SplitWork.path (some x) t.body.later.inner.inner
          keys := keys+2
      | .tree t,.tree _ =>
        keys := keys+2
        if t.body.front.head? != some x then
          ins := ins + SplitWork.path (some x) t.body.later.inner.inner
          keys := keys+2
      | _,_ => throw "retreated"
      unless valid next do throw "stale minimum"
      queue := next
      peak := max peak (size queue)
  unless (Adaptive.pop queue).isNone do throw "leftover"
  return [order,tests,cheap,reversal,copy,switched,keys,drop,ins,refresh,peak,merges]

def measure (d : Reverse.Index) (q : List Nat) (events : List Event) :
    Except String (List Nat) := do
  let old ← SplitWork.measure d q events
  let early ← trace true d q events
  let late ← trace false d q events
  return old ++ early ++ late

def permuted (alternate : Bool) (n : Nat) : (k : Nat) → Network (n+k)
  | 0 => fans n
  | k+1 =>
    if h : k < n then
      let j := if alternate then
        (if k < (n+1)/2 then 2*k else (n-1-k)*2+1)
        else if k+2 = n then k+1 else if k+1 = n then k-1 else k
      let p := Port.gate (⟨j,by dsimp [j];split_ifs <;> omega⟩ : Fin (n+k))
      .push (permuted alternate n k) p p
    else .push (permuted alternate n k) .one .one

private theorem same {n : Nat} (net : Network n) (x y : Measure Weight) :
    let g := graph net
    let d := Reverse.build g
    let q := (together d true true).queue
    let read := fun i => g[i]?
    let f := Reverse.users d
    let t := load (seeds x x) net
    Adaptive.run read (seeds y y) f n t (Adaptive.start q) =
      Adaptive.run read (seeds y y) f n t (Adaptive.immediate q) := by
  have h : Sorted (together (Reverse.build (graph net)) true true).queue := by
    rw [together_eq]
    exact Reader.sorted _ _ _
  dsimp only
  rw [Adaptive.transfer _ _ _ _ _ h,Adaptive.cached _ _ _ _ _ h]

def onGraph {n : Nat} (net : Network n) (expected : List (Nat × Bool))
    (swap : Bool := false) :=
  SplitWork.checkGraph Adaptive.start Adaptive.pop Adaptive.pushAll measure net expected swap

def prices : Except String (List (List Nat)) := do
  let mut z := []
  for n in [8,65,513] do
    for net in [layer n n,reversedLayer n n,SplitWork.weave n n,permuted true n n,permuted false n n] do
      z := (← onGraph net ((List.range (n+n)).map (·,true))) :: z
  let k := 513
  let cancel ← onGraph (layer k k) ((List.range k).map (·,false)) true
  let tie ← onGraph SplitWork.overlap ((List.range 4).map (·,true))
  let s := install rankedRoute bit ⟨511,true,true,false⟩ [true] [true]
  let (_,es,c) := update bit s [false] [false]
  return z.reverse ++ [cancel,tie,← measure s.index c.queue es]

def display : IO Unit := do
  match prices with
  | .ok rs => for row in rs do IO.println s!"{row}"
  | .error e => throw (IO.userError e)

end StackMachine.Wiring.Incremental.Chain.Joined.SwitchWork
