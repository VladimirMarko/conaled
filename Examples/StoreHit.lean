import Applications.Incremental.Pass
import Applications.Resources.FirstHitCost
import Applications.Resources.FirstHitFuture

/-! Observe a shortened prefix, edit its dormant part and request it again. -/
open Dijkstra.Store
namespace Examples.StoreHit
open Resources.FirstHitScan Resources.FirstHitScan.Edited

def one (v : Nat) : Input 1 := ⟨#v[v],1⟩

def setOne (v : Nat) : Edit 1 := .set 0 v

theorem reread (s : Session 1) (v : Nat) (h : s.result.steps = 1)
    (w : s.width = 1) (t : s.input.threshold = 1) :
    let z := process 0 0 s (setOne v)
    z.result.steps = 1 ∧ z.width = 1 ∧ z.input.threshold = 1 ∧ z.result.reads = 1 := by
  simp [process,setOne,bypass,h,limit,trim,w,resume,applyEdit,t,Retained.repair]

theorem every_read (s : Session 1) (vs : List Nat) (h : s.result.steps = 1)
    (w : s.width = 1) (t : s.input.threshold = 1) :
    (readsLost 0 0 s (vs.map setOne)).1 = vs.length := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨h',w',t',r⟩ := reread s v h w t
    rw [List.map_cons,readsLost]
    simp only [r,ih _ h' w' t',List.length_cons,Nat.add_comm]

theorem unbounded_reads (vs : List Nat) :
    let s := start 0 0 (one 0)
    s.result.reads + (readsLost 0 0 s (vs.map setOne)).1 = 1 + vs.length := by
  intro s
  rw [every_read s vs rfl rfl rfl]
  rfl

def base : Input 4 := ⟨#v[0,2,0,3],5⟩
def shrink : Edit 4 := .threshold 1
def patch : Edit 4 := .set 2 7

private theorem unused_tail :
    let s := play 0 0 base [shrink]
    let z := process 0 0 s patch
    let q := process 0 0 z (.threshold 5)
    s.result.cache = [0,2,2,5] ∧ z.result.cache = [0,2] ∧
    z.result.out = s.result.out ∧ z.result.reads = 0 ∧
    q.result.out = (3,9) ∧ q.result.reads = 1 ∧
    (Retained.repair (read z.input.rows) 4 0 0 5 s.result.cache).out = (4,5) := by decide +kernel

private theorem offset :
    let s := play 1 1 base [.threshold 3]
    let z := process 1 1 s (.set 0 37)
    let u := process 1 1 z (.set 1 0)
    let r := process 1 1 u (.threshold 77)
    s.result.out = (2,3) ∧ z.result = {s.result with cost := 0,reads := 0} ∧
    u.result.out = (4,4) ∧ r.result.out = (4,4) ∧ r.result.reads = 0 := by decide +kernel

private theorem mixed :
    let p := [shrink,patch,.threshold 5,.set 1 0,.threshold 0]
    let x := p.foldl applyEdit base
    let s := (play 0 0 base p).result
    FirstHit (read x.rows) 4 (0,(0,x.threshold)) s.steps s.out ∧
    (compiled 4 (arrayRead x.rows.toArray) (0,(0,x.threshold))).1 = s.out := by
  apply play_correct (by decide)
  intro j hj
  simp [arrayRead,Edited.read,finiteRead,hj,Dijkstra.Store.lookup]

private theorem terminal :
    (play 4 0 base [patch,.threshold 6]).result.out = (4,0) ∧
    (play 0 0 base [.threshold 0,.set 0 5]).result.out = (0,0) := by decide +kernel

variable {n : Nat}

private theorem fixed_store (ts : List Nat) :
    let s := start 0 0 base
    let ds := ts.map (Edit.threshold (n := 4))
    let t := readsLost 0 0 s ds
    s.result.reads + t.1 ≤ 4 := by
  have no_loss (s : Session 4) (us : List Nat) :
      (readsLost 0 0 s (us.map Edit.threshold)).2 = 0 := by
    induction us generalizing s with
    | nil => rfl
    | cons t us ih => simp [readsLost,discarded,limit,ih]
  simpa only [no_loss,Nat.add_zero,Nat.sub_zero] using
    (total_reads (Nat.zero_le 4) 0 base (ts.map Edit.threshold)).2

private theorem preference (ds : List (Edit 4)) :
    let u := first 0 0 base
    let r := liteRun 0 0 u.1 ds
    r.2 + ds.length < initialCost 0 0 base + bills 0 0 (start 0 0 base) ds := by
  have b := (lower_bill (Nat.zero_le 4) 0 base ds).2
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_left _ _) _) b

open Incremental

private theorem one_cell (v : Nat) :
    Future.answers applyEdit (meaning 0 0) (one v) =
      Future.answers applyEdit (meaning 0 0) ⟨#v[v],2⟩ := by
  apply (answers_iff (by decide) _ _ _).mpr
  exact ⟨fun _ _ _ => rfl, fun _ => by simp [one], fun h => by omega⟩

private theorem two_cells :
    let x : Input 2 := ⟨#v[3,0],1⟩
    let y : Input 2 := ⟨#v[3,0],2⟩
    meaning 0 0 x = meaning 0 0 y ∧
    ∃ ds : List (Edit 2), ds.length = 1 ∧
      Future.answers applyEdit (meaning 0 0) x ds ≠ Future.answers applyEdit (meaning 0 0) y ds := by
  intro x y
  have same : meaning 0 0 x = meaning 0 0 y := by decide +kernel
  refine ⟨same,?_⟩
  have diff : ¬ Same 0 0 x y := fun h => (by decide : ¬ (2 ≤ 0+1)) ((h.2.2 (by decide) 1).mp le_rfl)
  obtain ⟨ds,l,w⟩ := short_witness (by decide) 0 diff
  cases ds with
  | nil => exact False.elim (w same)
  | cons d ds => exact ⟨d::ds, by simp at l; simp [l], w⟩

private theorem cannot_merge {r : Stateful.Ops (changes 2) (replacement (Nat × Nat))}
    {V : Input 2 → r.State → Prop} (ok : Stateful.Laws (meaning 0 0) r V)
    {s : r.State} (hx : V ⟨#v[3,0],1⟩ s) (hy : V ⟨#v[3,0],2⟩ s) : False := by
  have h := shared (by decide) ok hx hy
  exact (by decide : ¬ (2 ≤ 0+1)) ((h.2.2 (by decide) 1).mp le_rfl)

private theorem agree_after_edits (x : Input n) (ds : List (Edit n)) :
    let r := stops n 0 0
    let t := ops n 0 0
    r.observe (r.replay (r.init x) ds) = t.observe (t.replay (t.init x) ds) := by
  have h := stop_laws (Nat.zero_le n) 0
  have k := laws (Nat.zero_le n) 0
  exact (h.replay x _ (h.init x) ds).trans (k.replay x _ (k.init x) ds).symm

private theorem no_new_reads (s : Session n) (x : Input n) (h : Good 0 0 x s)
    (d : Edit n) (le : (process 0 0 s d).result.steps ≤ limit 0 s.width d) :
    (process 0 0 s d).result.reads = 0 := by
  rw [read_count h d]
  simp [Nat.sub_eq_zero_of_le le]

def line (name : String) (i a : Nat) (x : Input n) (ds : List (Edit n)) :
    Except String String := do
  let mut z := start i a x
  let mut w := x
  let mut light := first i a x
  let ref := native n (Edited.read x.rows) (i,(a,x.threshold))
  unless z.result.out == ref.1 && light.1.out == ref.1 do throw name
  let mut spent := initialCost i a x
  let mut fresh := ref.2+2
  let mut reads := z.result.reads
  let mut invalid := 0
  let mut copies := 0
  let mut visits := z.result.steps
  let mut skipped := 0
  let mut steps := z.result.steps
  for d in ds do
    w := applyEdit w d
    let y := process i a z d
    let l := lightweight i a light.1 d
    light := (l.1,light.2+l.2)
    let r := native n (Edited.read w.rows) (i,(a,w.threshold))
    unless y.result.out == r.1 && y.result.out == light.1.out do throw name
    fresh := fresh + 1 + r.2 + 2
    spent := spent + updateCost i z d y
    reads := reads + y.result.reads
    invalid := invalid + discarded i z d
    let l := limit i z.width d
    if l < z.width then copies := copies+l
    steps := steps+y.result.steps
    if bypass i z.result.steps d then skipped := skipped+1
    else visits := visits+y.result.steps
    z := y
  unless z.width + invalid == reads && 10*steps + 9 + 10*ds.length == fresh do throw name
  return s!"{name} {[n,i,a,ds.length,steps,skipped,visits,copies,invalid,reads,z.width,fresh,spent,light.2]}"

def report : Except String (List String) := do
  let long : Input 64 := ⟨Vector.replicate 64 1,32⟩
  let edits (j : Fin 64) := (List.replicate 16 [Edit.set j 2,.set j 1]).flatten
  return [
    ← line "tail" 0 0 base [shrink,patch,.threshold 5],
    ← line "offset" 1 1 base [.threshold 3,.set 0 37,.set 1 0,.threshold 77],
    ← line "fixed" 0 0 (⟨base.rows,2⟩ : Input 4) ([1,5,0,6,2].map .threshold),
    ← line "early" 0 0 long (edits 0),
    ← line "last" 0 0 long (edits 31),
    ← line "next" 0 0 long (edits 32),
    ← line "warm" 0 0 long (.threshold 64 :: .threshold 32 :: edits 32),
    ← line "late" 0 0 long (edits 63),
    ← line "inactive" 0 0 (⟨long.rows,0⟩ : Input 64) (edits 63),
    ← line "unbounded" 0 0 (one 0) ([1,0,1,0,1,0].map setOne)]

def display : IO Unit := do
  match report with
  | .error e => throw (IO.userError e)
  | .ok rows => for row in rows do IO.println row

end Examples.StoreHit
