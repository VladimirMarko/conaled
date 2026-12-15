import Applications.Resources.BalancedHit
import Examples.StoreHit

/-! Compare threshold searches and point replacements on the same
vector. Keep previous-stop skips in both incremental routes. -/
namespace Examples.BalancedWork
open Resources.FirstHitScan Resources.FirstHitScan.Edited Balanced
variable {n : Nat}

def buildBill (n i : Nat) :=
  let m := n-i
  let j := m-1
  2*n + i + 3*m + 3*max 1 (m+j) + 4*j + m

def price (i : Nat) (d : Edit n) (path : Nat) :=
  match d with
  | .threshold _ => 1
  | .set j _ => 5 + if j.val < i then 0 else 3 + 11*(path-1)

def line (name : String) (i a : Nat) (x : Input n) (ds : List (Edit n)) : Except String String := do
  let (d,b) := Balanced.init i a x
  let mut tree := d
  let (s,b₀) := first i a x
  unless tree.base.out == s.out do throw name
  let mut lite := s
  let mut lightBill := b₀
  let mut plain := b₀
  let mut steps := (b₀-9)/10
  let mut reads := steps
  let mut descent := b
  let mut setup := buildBill n i + b+2
  let mut edits := 0
  let mut copies := 0
  for action in ds do
    let (y,c) := lightweight i a lite action
    let (v,path,cost) := Balanced.repair i a tree action
    let u := applyEdit lite.input action
    let r := native n (Edited.read u.rows) (i,(a,u.threshold))
    unless r.1 == y.out && y.out == v.base.out && v.base.input.rows == u.rows do throw name
    steps := steps+(r.2-7)/10
    reads := reads+(if ignoreEdit i lite.out.1 action then 0 else (r.2-7)/10)
    plain := plain+r.2+3
    lightBill := lightBill+c
    edits := edits+price i action path
    copies := copies+path
    setup := setup+price i action path+cost+2
    descent := descent+cost
    lite := y
    tree := v
  return s!"{name} {[n,i,a,ds.length,steps,reads,copies,buildBill n i,edits,descent,plain,lightBill,setup]}"

def report : Except String (List String) := do
  let x : Input 64 := ⟨Vector.replicate 64 1,32⟩
  let alt (j : Fin 64) := (List.replicate 16 [Edit.set j 2,.set j 1]).flatten
  let jump (l h r : Nat) : List (Edit 64) :=
    (List.replicate r [Edit.threshold h,.threshold l]).flatten
  return [
    ← line "done" 4 0 StoreHit.base [StoreHit.patch,.threshold 7],
    ← line "tail" 0 0 StoreHit.base [StoreHit.shrink,StoreHit.patch,.threshold 5],
    ← line "offset" 1 1 StoreHit.base [.threshold 3,.set 0 37,.set 1 0,.threshold 77],
    ← line "short" 0 0 {x with threshold := 1} (jump 1 2 16),
    ← line "long" 0 0 x (jump 32 64 16),
    ← line "early" 0 0 x (alt 0),
    ← line "last" 0 0 x (alt 31),
    ← line "next" 0 0 x (alt 32),
    ← line "warm" 0 0 x (.threshold 64 :: .threshold 32 :: alt 32),
    ← line "inactive" 0 0 {x with threshold := 0} (alt 63),
    ← line "one" 0 0 x (jump 32 64 1),
    ← line "two" 0 0 x (jump 32 64 2)]

def display : IO Unit := do
  match report with
  | .ok lines => for l in lines do IO.println l
  | .error e => throw (IO.userError e)

def observe (i a : Nat) (x : Input n) (ds : List (Edit n)) :=
  let s := (Balanced.init i a x).1
  (ds.foldl (fun t d => (Balanced.repair i a t d).1) s).base.out

private theorem dormant :
    observe 0 0 StoreHit.base [StoreHit.shrink,StoreHit.patch] = (2,2) ∧
    observe 0 0 StoreHit.base [StoreHit.shrink,StoreHit.patch,.threshold 5] = (3,9) := by
  decide

private theorem ties :
    observe 0 0 StoreHit.base [.threshold 2] = (2,2) ∧
    observe 1 1 StoreHit.base [.threshold 3] = (2,3) ∧
    observe 1 1 StoreHit.base [.threshold 1] = (1,1) ∧
    observe 1 1 StoreHit.base [.threshold 77] = (4,6) ∧
    observe 4 0 StoreHit.base [] = (4,0) := by
  decide

private theorem minimal (t : Nat) :
    let x := {StoreHit.base with threshold := t}
    ∃ k, FirstHit (Edited.read x.rows) 4 (1,1,t) k (Balanced.init 1 1 x).1.base.out :=
  (Balanced.correct (i := 1) (a := 1) (x := {StoreHit.base with threshold := t})
    (by decide) (Incremental.Ordered.Segment.prepare_spec weight _).1).1

private theorem history (ps : List (Edit 4)) :
    observe 1 1 StoreHit.base ps = meaning 1 1 (ps.foldl applyEdit StoreHit.base) :=
  indexed_history (by decide) 1 StoreHit.base ps

private theorem after_edits (d e : Edit 4) :
    let z := Balanced.repair 1 1 (Balanced.repair 1 1 (Balanced.init 1 1 StoreHit.base).1 d).1 e
    let height := 3 * Nat.clog 2 (4-1) + 1
    z.2.1 ≤ height ∧ z.2.2 ≤ 7*height + 4 :=
  path_bounds (by decide) (repair_ok (by decide) (init_ok (by decide) 1 StoreHit.base) d) e

end Examples.BalancedWork
