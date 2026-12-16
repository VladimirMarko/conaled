import Examples.WordPending
import Examples.WordUnionWork

/-! Replay notifications against both implementations on the same gate events. -/

namespace StackMachine.Wiring.Incremental.Chain.Joined
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding Search Frontier

def meter (d : Reverse.Index) (q : List Nat) (events : List Event) :
    Except String (List Nat) := do
  let mut old := q
  let mut fast := Pending.beginWith q
  let mut tests := 0
  let mut copies := 0
  let mut moves := 0
  let mut misses := 0
  let mut before := 0
  let mut calls := 0
  let mut slow := 0
  let mut oldCells := 0
  let mut cap := 0
  for e in events do
    if fast.front.isEmpty then moves := moves+fast.rear.length
    let some (k,u) := Pending.pop fast | throw "missing fast"
    let i::is := old | throw "missing list"
    unless k == e.gate && k == i do throw "head"
    old := is
    fast := u
    let xs := active d (i+2) e.changed
    calls := calls+xs.length
    let mut expected := 0
    for x in xs do
      let a := enqueue x old
      expected := expected + a.2
      oldCells := oldCells+conses old [x]
      let hit := fast.front.head?.any (fun y => x ≤ y)
      if !fast.front.isEmpty then tests := tests+1
      if hit then
        if fast.front.head? != some x then copies := copies+1
      else
        cap := cap+1
        if fast.cap < x then copies := copies+1
        else
          slow := slow+1
          tests := tests+a.2
          copies := copies+conses old [x]
          if !fast.rear.isEmpty then
            moves := moves+fast.rear.length
            misses := misses+fast.front.length
      fast := Pending.add x fast
      old := a.1
      unless old == Pending.view fast do throw "pending"
    unless e.comparisons == expected do throw "comparisons"
    before := before+expected
  unless old.isEmpty && (Pending.pop fast).isNone do throw "leftover"
  return [q.length,events.length,(events.filter Event.changed).length,calls,before,oldCells,
    tests+cap,cap,slow,copies,moves,misses]

def reversedLayer (n : Nat) : (k : Nat) → Network (n+k)
  | 0 => fans n
  | k+1 =>
    if h : 0 < n then
      let p := Port.gate (⟨n-1-k,by omega⟩ : Fin (n+k))
      .push (reversedLayer n k) p p
    else .push (reversedLayer n k) .one .one

def asLayers (n : Nat) (flip : Bool) (swap : Bool := false) : Except String (List Nat) := do
  let net := if flip then reversedLayer n n else layer n n
  let g := graph net
  let d := Reverse.build g
  let l := measureOf bit [true]
  let r := measureOf bit [false]
  let t := load (seeds l (if swap then r else l)) net
  let seed := seeds r (if swap then l else r)
  let z := together d true true
  let read := fun i => g[i]?
  let a := Reader.run read seed (Reverse.users d) (n+n) t z.queue
  let b := Pending.run read seed (Reverse.users d) (n+n) t (Pending.beginWith z.queue)
  let expected := if swap then (List.range n).map (·,false)
                  else (List.range (n+n)).map (·,true)
  unless Reader.visits a.2 == b.2 && b.2 == expected do throw "layers"
  let fresh := load seed net
  for j in List.range (n+n) do
    if changed (PositiveTrie.get b.1 j) (PositiveTrie.get a.1 j) ||
      changed (PositiveTrie.get b.1 j) (PositiveTrie.get fresh j) then throw "store"
  meter d z.queue a.2


private theorem forward {n : Nat} (net : Network n) (x y : Measure Weight) :
    let g := graph net
    let d := Reverse.build g
    let q := (together d true true).queue
    let u := Pending.run (fun i => g[i]?) (seeds y y) (Reverse.users d)
      n (load (seeds x x) net) (Pending.beginWith q)
    Sorted (u.2.map Prod.fst) := by
  apply Pending.ordered _ _ _ (ranked net) (Reverse.build_spec _)
  rw [together_eq]
  exact Reader.sorted _ _ _

private theorem layered (n : Nat) (flip : Bool) (x y : Measure Weight) :
    let net := if flip then reversedLayer n n else layer n n
    let g := graph net
    let d := Reverse.build g
    let f := Reverse.users d
    let t := load (seeds x x) net
    let q := (together d true true).queue
    let old := Reader.run (fun i => g[i]?) (seeds y y) f (n+n) t q
    Pending.run (fun i => g[i]?) (seeds y y) f (n+n) t (Pending.beginWith q) =
      (old.1,Reader.visits old.2) := by
  apply Pending.transfer
  rw [together_eq]
  exact Reader.sorted _ _ _

private theorem middle :
    let q := Pending.beginWith [1,5,7]
    let a := Pending.add 11 q
    let b := Pending.add 9 a
    let c := Pending.add 11 a
    Pending.view q = [1,5,7] ∧ Pending.view a = [1,5,7,11] ∧
      Pending.view b = [1,5,7,9,11] ∧ Pending.view c = Pending.view a := by
  decide +kernel

private theorem old_lookup (n : Nat) (es : List Action) (i : Nat) :
    let d : Source := ⟨n,true,true,false⟩
    let u := es.foldl follow (d,[true],[true])
    let s := es.foldl (applyFeed bit) (install rankedRoute bit d [true] [true])
    (s.view (PositiveTrie.empty [])).get i = ((bind u.1.code u.2.1 u.2.2).fresh bit).get i := by
  simp only [applyFeed_eq]
  exact (observed bit _ _ _ _ _).2

def asChain (n : Nat) : Except String (List (List Nat)) := do
  let a : Source := ⟨n,true,true,false⟩
  let s := install rankedRoute bit a [true] [true]
  let t := applyFeed bit s (.patch a (.first false false))
  let get := fun d => ((d : Device Weight Reverse.Index).view (PositiveTrie.empty [])).get 0
  let mut rows := []
  for d in [s,t] do
    for y in [[true],[false]] do
      let (b,es,c) := update bit d [false] y
      let (v,vs) := feed bit d [false] y
      unless Reader.visits es == vs && get b == get v do throw "chain"
      for j in List.range (d.src.middle+2) do
        if changed (PositiveTrie.get b.table j) (PositiveTrie.get v.table j) then throw "chain store"
      let row ← meter d.index c.queue es
      rows := row :: rows
  unless (get (feed bit s [false] [true]).1).1 == some false &&
    (get (feed bit t [false] [true]).1).1 == some true do throw "stale"
  return rows.reverse

def prices : Except String (List (List Nat)) := do
  let mut z := []
  for m in [1,8,65,513] do
    for f in [false,true] do
      z := (← asLayers m f) :: z
  return z.reverse ++ [← asLayers 513 false true] ++ (← asChain 511)

def showPending : IO Unit := do
  match prices with
  | .ok rows => for row in rows do IO.println s!"{row}"
  | .error e => throw (IO.userError e)

end StackMachine.Wiring.Incremental.Chain.Joined
