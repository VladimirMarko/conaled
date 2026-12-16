import Examples.WordUnion

/-! Count persistent list cells separately from comparisons.
Replay downstream notifications against the old queue operations. -/
namespace StackMachine.Wiring.Incremental.Chain.Joined
open Applications.Parallel.PrefixDAG Sparse Slots Rebinding Search Frontier

private theorem ascending (d : Reverse.Index) :
    let l := (Reverse.users d 0).reverse
    let r := (Reverse.users d 1).reverse
    let z := Frontier.union l r
    z.1 = (notify l r).1 ∧ z.2 ≤ l.length + r.length - 1 ∧ z.2 ≤ z.1.length :=
  ⟨exact_queue (List.pairwise_reverse.mpr (descending d 0))
    (List.pairwise_reverse.mpr (descending d 1)),work _ _⟩

private theorem old_start (w : Network n) (x y : Bool) :
    (together (Reverse.build (graph w)) x y).queue = (pending (directory (graph w)) x y).1 :=
  (together_eq _ _ _).trans (Reader.start_eq (Reverse.build_spec _) x y)

private theorem duplicate :
    let w := Network.push Network.empty (.input 1) (.input 1)
    let d := Reverse.build (graph w)
    Reverse.users d 1 = [0] ∧ (together d false true).queue = [0] ∧
    (together d true false).queue = [] := by decide +kernel

private theorem schedules (d : Reverse.Index) :
    let z := together d true true
    z.tests ≤ (Reverse.users d 0).length + (Reverse.users d 1).length ∧
      z.reversed + z.copied ≤ 2*((Reverse.users d 0).length + (Reverse.users d 1).length) :=
  together_bound d true true

private theorem during_run (q : List Nat) (h : Sorted q) (d : Reverse.Index) (i : Nat) :
    let xs := Reverse.users d (i+2)
    let z := offer q xs
    z.queue = (notify q xs).1 ∧ z.tests ≤ q.length + xs.length :=
  ⟨offer_spec h (descending d _),(offer_bound _ _).1⟩

private theorem front (j : Nat) :
    (offer [j+2] [j+1,j]).tests = 1 ∧ (offer [j+2] [j+1,j]).copied = 0 := by
  simp [offer]

private theorem after_patch (a : Source) (p : Patch) (x y : List Bool) :
    let s := (modify rankedRoute (install rankedRoute bit a [true] [true]) p).1
    let t := ((loadSource bit a [true] [true]).edit p).1
    Reader.visits (update bit s x y).2.1 = Reader.visits (rebind bit t x y).2.1 :=
  let init := install_related rankedRoute bit ranked_sound a [true] [true]
  let h := init.modify ranked_sound (correct_loadSource bit a [true] [true]).exact p
  (projected bit h.1 x y).2

private theorem events_after_patch (a : Source) (p : Patch) (x y : List Bool) :
    let s := (modify rankedRoute (install rankedRoute bit a [true] [true]) p).1
    (update bit s x y).2.1 = (refresh rankedRoute bit s x y).2.1 :=
  (update_eq bit _ _ _).2

private theorem arrival (n : Nat) (events : List Action) (i : Nat) :
    let d : Source := ⟨n,true,true,false⟩
    let edits := [.patch d (.first false false), .input [false] [true]] ++ events
    let u := edits.foldl follow (d,[true],[true])
    let s := edits.foldl (command bit) (install rankedRoute bit d [true] [true])
    (s.view (PositiveTrie.empty [])).get i = ((bind u.1.code u.2.1 u.2.2).fresh bit).get i :=
  (observed bit _ _ _ _ _).2

def conses (q xs : List Nat) := (xs.foldl (fun s x =>
  let k := (s.1.takeWhile (· < x)).length
  let cells := k + if s.1[k]? = some x then 0 else 1
  ((enqueue x s.1).1,s.2+cells)) (q,0)).2

def single (q xs : List Nat) : Except String (List Nat) := do
  let a := notify q xs
  let b := mergeReversed q xs
  let c := offer q xs
  unless a.1 == b.queue && a.1 == c.queue do throw "union"
  return [q.length,xs.length,a.1.length,a.2,conses q xs,b.tests,b.reversed,b.copied,
    c.tests,c.reversed,c.copied]

def initial (d : Reverse.Index) (x y : Bool) : Except String (List Nat) := do
  let a := Reader.start (Reverse.users d) x y
  let b := together d x y
  let l := active d 0 x
  let r := active d 1 y
  unless a.1 == b.queue do throw "start"
  return [l.length,r.length,a.1.length,a.2,conses [] (l++r),b.tests,b.reversed,b.copied]

def fans : (n : Nat) → Network n
  | 0 => .empty
  | n+1 => .push (fans n) (.input 0) (.input 1)

def parallel (n : Nat) : Except String (List Nat) := do
  let net := fans n
  let g := graph net
  let d := Reverse.build g
  let l := measureOf bit [true]
  let r := measureOf bit [false]
  let t := load (seeds l l) net
  let s := together d true true
  let read := fun i => g[i]?
  let u := Reader.run read (seeds r r) (Reverse.users d) n t s.queue
  let v := Reader.run read (seeds r r) (Reverse.users d) n t (Reader.start (Reverse.users d) true true).1
  unless Reader.visits u.2 == Reader.visits v.2 do throw "parallel"
  return (← initial d true true) ++ [u.2.length,(u.2.filter Event.changed).length,
    (u.2.map Event.comparisons).sum]

def later (d : Reverse.Index) (q : List Nat) (es : List Event) : Except String Nat := do
  let mut pending := q
  let mut copies := 0
  for e in es do
    match pending with
    | [] => throw "missing notification"
    | i::is =>
      unless e.gate == i do throw "out of order"
      let xs := active d (i+2) e.changed
      let u := notify is xs
      unless e.comparisons == u.2 do throw "event charge"
      pending := u.1
      copies := copies + conses is xs
  unless pending.isEmpty do throw "lost notifications"
  return copies

def versions (n : Nat) : Except String (List (List Nat)) := do
  let a : Source := ⟨n,true,true,false⟩
  let s := install rankedRoute bit a [true] [true]
  let t := command bit s (.patch a (.first false false))
  let fromOld := command bit s (.input [false] [true])
  let fromNew := command bit t (.input [false] [true])
  let get := fun d => ((d : Device Weight Reverse.Index).view (PositiveTrie.empty [])).get 0
  unless (get fromOld).1 == some false && (get fromNew).1 == some true do throw "versions"
  let mut rows := []
  for d in [s,t] do
    for y in [[true],[false]] do
      let (b,es,c) := update bit d [false] y
      let (v,vs,_) := refresh rankedRoute bit d [false] y
      unless Reader.visits es == Reader.visits vs && get b == get v do throw "chain"
      let head ← initial d.index true (y == [false])
      let cells ← later d.index c.queue es
      let wake := (es.filter Event.changed).map fun e => (Reverse.users d.index (e.gate+2)).length
      rows := (head ++ [es.length,wake.length,wake.sum,(es.map Event.comparisons).sum,cells]) :: rows
  return rows.reverse

/-- Each gate in the second layer reads its own first-layer gate twice. -/
def layer (n : Nat) : (k : Nat) → Network (n+k)
  | 0 => fans n
  | k+1 =>
    if h : 0 < n then
      let p := Port.gate (⟨k,by omega⟩ : Fin (n+k))
      .push (layer n k) p p
    else .push (layer n k) .one .one

def delayed (n : Nat) : Except String (List Nat) := do
  let net := layer n n
  let g := graph net
  let d := Reverse.build g
  let l := measureOf bit [true]
  let r := measureOf bit [false]
  let t := load (seeds l l) net
  let z := together d true true
  let u := Reader.run (fun i => g[i]?) (seeds r r) (Reverse.users d) (n+n) t z.queue
  let es := u.2
  unless Reader.visits es == (List.range (n+n)).map (·,true) do throw "layers"
  let copies ← later d z.queue es
  let wake := es.map fun e => (Reverse.users d (e.gate+2)).length
  return (← initial d true true) ++ [es.length, wake.length, wake.sum,
    (es.map Event.comparisons).sum, copies]

def report : Except String (List (List Nat)) := do
  let q := List.range 513
  let high := q.map (·+513)
  return [← single [] [], ← single q [], ← single [] q.reverse,
    ← single q [0], ← single q [513], ← single q [512,511],
    ← single high [1,0], ← single q [1,0], ← single high q.reverse,
    ← single (q.map (2*·)) (q.map (fun i => 2*i+1)).reverse,
    ← parallel 1, ← parallel 2, ← parallel 4, ← parallel 5, ← parallel 6, ← parallel 513] ++
    (← versions 511) ++ [← delayed 513]

def display : IO Unit := do
  match report with
  | .ok rows => for row in rows do IO.println s!"{row}"
  | .error e => throw (IO.userError e)

end StackMachine.Wiring.Incremental.Chain.Joined
