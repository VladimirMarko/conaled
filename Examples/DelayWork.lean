import Applications.Incremental.Matching.DelaySchedule
import Examples.SwitchWork

/-! Replay mixed schedules against the raw occurrence reference. -/
namespace Examples.DelayWork
open Incremental.Matching Incremental.Matching.Delay Examples.MatchingWork Dijkstra.Store
variable {n : Nat}

/-- In the first batch the second key changes while the first is treated as
stale. The next accepted batch edits the first key. -/
private theorem restore_again :
    let d := load true ([0,1] : Bag 2) [0,1]
    let e := lower cross
    let y := (fire e (fun _ _ => .scan) d [(1,(1,1))]).1
    let z := fire e (fun _ _ => .keep) y [(0,(1,0))]
    let t := fire e (fun _ _ => .keep) z.1 [(1,(1,0))]
    y.live = false ∧ z.1.live = true ∧ z.2 = (true,6,1,true) ∧
      (lookup z.1.index.rows 1).2.result = 4 ∧ t.2 = (true,8,2,true) := by
  decide +kernel

/-- Moving a match can invalidate traces even with a zero output change.
A rejected deletion and a cancelling pair preserve the original mode. -/
private theorem zero_change :
    let d := load true ([0] : Bag 2) [0,1]
    let go := fire (lower cross) (fun _ _ => .scan) d
    let moved := go [(0,(-1,0)),(1,(1,0))]
    let refused := go [(1,(-1,0))]
    let empty := go [(1,(-1,0)),(1,(1,0))]
    moved.2 = (true,1,0,true) ∧ moved.1.live = false ∧
      (lookup moved.1.index.rows 1).1 = (1,1) ∧
      refused.2 = (false,1,0,true) ∧ refused.1.live = true ∧
      empty.2 = (true,1,0,true) ∧ empty.1.live = true := by
  decide +kernel

private theorem forced :
    ∀ m, Allowed false m →
      price 64 20 true m + (optimum 64 false false [64]).get m.active > 385 ∨
      price 64 20 true m + (optimum 64 false false [1]).get m.active > 210 := by
  intro m
  cases m <;> unfold Allowed <;> decide +kernel

private theorem terminal_fork :
    (optimum 64 true true [1]).warm = 10 ∧
    (optimum 64 true true [1,64,64,64]).warm = 1158 ∧
    ∀ m, price 64 1 true m + finish 64 true m.active > 10 ∨
      price 64 1 true m + (optimum 64 true true [64,64,64]).get m.active > 1158 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro m
  cases m <;> decide +kernel

private theorem next_after_restore (w : Bool) (l u : Bag n) (ps : List (Pick n × Batch n))
    (f : Pick n) (p : Batch n) :
    let x := (ps.map Prod.snd).foldl submit (bags l u)
    let y := submit x p
    let z := fire (lower cross) f (playWith (lower cross) (load w l u) ps) p
    Valid cross warmRule y.val (deliver (lower cross) z.1).index :=
  (delivered (history_ok w l u ps f p).1).2

private theorem from_load (w : Bool) (l u : Bag n) (ps : List (Batch n)) :
    let d := load w l u
    IsLeast {z | ∃ ms, Schedule true (widths (bags l u) ps) ms ∧
      paid false d (expand (bags l u) ps ms) = z}
      (onlinePaid false (bounded (3*n/4)) d ps) :=
  optimal_bounded (load_ok w l u) ps

private theorem small_saves (l u : Bag n) (ps : List (Batch n)) (w : Bool) :
    let d := load w l u
    onlinePaid true (fun _ _ => .compact) d ps <
      onlinePaid true (bounded (3*n/4)) d ps +
        ((widths (bags l u) ps).map (decision n)).sum + 2 :=
  cheaper_fixed (load_ok w l u) ps true

def inspect (d : Device n) (expected : Slots n) : Bool :=
  (List.finRange n).all fun i =>
    let p := lookup d.index.rows i
    let a := lookup expected i
    p.1 == a && (!d.live || p.2.result == a.1*a.2)

def simulate (expr : Expr) (d : Device n) (l u : Bag n) (ps : List (Batch n))
    (f : Pick n) : Except String (List Nat) := do
  let mut s := d
  let mut current := Vector.ofFn (profile l u)
  unless inspect s current && s.index.total == (pairs l u : ℤ) && s.downstream == s.index.total do
    throw "load"
  let mut bill := 0
  let mut changes := 0
  let mut revivals := 0
  for p in ps do
    let (rows,o) := reference current p
    let k := (List.finRange n).countP fun i => lookup current i != lookup rows i
    let (t,a) := fire expr f s p
    unless inspect t rows && a == o && t.downstream == a.2.1 do throw "update"
    let q := (group s.scratch p).2
    let m := f s.live q
    if k != 0 then
      unless k == q.length && m.active == t.live do throw "support"
      bill := bill + price n k s.live m
      if s.live != t.live then
        changes := changes+1
        if t.live then revivals := revivals+1
    else
      unless s.live == t.live do throw "spurious switch"
    current := rows
    s := t
  let final := deliver expr s
  unless final.live && inspect final current && final.index.total == s.index.total do throw "trace"
  return [bill,bill+finish n true s.live,changes,revivals]

def costsFor (n : Nat) (ks : List Nat) (w : Bool) :=
  [false,true].flatMap fun extra =>
    [false,true].map fun demand => (optimum n extra demand ks).get w

def line (name : String) (l u : Bag n) (ps : List (Batch n)) : Except String String := do
  let (vol,_) ← trial l u ps
  let (_,ks) := Examples.SwitchWork.referenceRun l u ps
  let work := 9*vol.records + vol.grouped + 6*vol.checked + 5*vol.installed + 9*vol.batches
  let common := 13*n + 7*(l.length+u.length) + 2*l.length + 5 + work
  let overhead := 2*ks.sum + 4*ks.length
  let mut lines := []
  let expr := lower cross
  for w in [false,true] do
    let d := load w l u
    let run := simulate expr d l u ps
    let opt := costsFor n ks w
    let fixed ← run (fun _ _ => .keep)
    let scanOnly ← run (fun _ _ => .scan)
    let localOnly ← run (fun _ _ => .compact)
    let short ← run (chooseBatch false)
    let full ← run (chooseBatch true)
    unless full.head? == opt[2]? do throw "online"
    let limit := 3*n/4
    let shortCut ← run (bounded limit)
    unless shortCut == full && full.head? == some (onlinePaid false (bounded limit) d ps) do
      throw "branch charge"
    let fast := 2 + 2*(ks.map fun k => min k limit).sum + 3*ks.length
    let prices := [common + (if w then 7*n else 0), overhead+ks.length, overhead, fast]
    lines := s!"{name} {w} {prices} {opt} {fixed.take 2} {scanOnly.take 2} {localOnly.take 2} {short} {full}"::lines
  return String.intercalate "\n" lines.reverse

def report : Except String (List String) := do
  let patch (k : Nat) : Batch 64 := ((List.finRange 64).take k).map (·,(1,1))
  let undo (p : Batch 64) := p.map fun a => (a.1,-a.2)
  let pos := patch 1
  let dense := patch 64
  let burst := List.replicate 12 pos ++ [dense] ++ List.replicate 12 (undo pos) ++ [undo dense]
  return [
    ← line "transfer" [0] [0,1] ([[(0,(-1,0)),(1,(1,0))],[(1,(-1,0))]] : List (Batch 2)),
    ← line "empty" [] [] [undo pos,[],pos ++ undo pos],
    ← line "mixed" [] [] [undo pos,dense,[],pos ++ undo pos,undo dense,pos],
    ← line "old" [] [] [patch 15,dense],
    ← line "fork" [] [] [patch 20,dense],
    ← line "stay" [] [] [patch 20,pos],
    ← line "five" [] [] (List.replicate 5 pos),
    ← line "sparse" [] [] (alternating pos),
    ← line "final" [] [] [pos,dense,dense,dense],
    ← line "bursts" [] [] (burst ++ burst),
    ← line "dense" [] [] (alternating dense)]

def display : IO Unit := do
  match report with
  | .ok rows => for row in rows do IO.println row
  | .error e => throw (IO.userError e)
end Examples.DelayWork
