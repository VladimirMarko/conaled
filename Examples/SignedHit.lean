import Applications.Resources.SignedHit
import Applications.Resources.BalancedHit
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Recover the positive-residual natural search and compare
signed policies under the same mixed edits. -/
namespace Resources.SignedHit
open Incremental.Ordered Sequences.OrderedSummary

theorem nonnegative (xs : List ℕ) :
    let p := summary weight (xs.map (fun x : Nat => (x : ℤ)))
    p.high = p.total := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,
      show (x : ℤ) :: xs.map (fun x : Nat => (x : ℤ)) =
        [(x : ℤ)] ++ xs.map (fun x : Nat => (x : ℤ)) from rfl,
      summary_append,summary_singleton]
    have pos := (summary weight (xs.map (fun x : Nat => (x : ℤ)))).start
    dsimp only at ih ⊢
    simp only [high_mul,total_mul,weight]
    omega

theorem nat_seek (xs : List ℕ) (t : ℕ) (pos : 0 < t) :
    let u := Segment.prepare weight (xs.map (fun x : Nat => (x : ℤ)))
    let v := Segment.prepare FirstHitScan.Edited.Balanced.weight xs
    (seek u t).steps = (FirstHitScan.Edited.Balanced.seek v t).steps ∧
      (seek u t).amount = (FirstHitScan.Edited.Balanced.seek v t).amount := by
  let v := Segment.prepare FirstHitScan.Edited.Balanced.weight xs
  let z := FirstHitScan.Edited.Balanced.seek v t
  have hz : FirstHitScan.Edited.Balanced.Fits xs t z :=
    (FirstHitScan.Edited.Balanced.seek_spec (Segment.prepare_spec _ _).1 pos).1
  have eq (j) : ((xs.map (fun x : Nat => (x : ℤ))).take j).sum = ((xs.take j).sum : ℤ) := by
    rw [← List.map_take]
    exact (Nat.cast_list_sum (R := ℤ) _).symm
  have lift : Fits (xs.map (fun x : Nat => (x : ℤ))) t ⟨z.steps,z.amount,0⟩ := by
    obtain ⟨b,e,l,h⟩ := hz
    simp only [Fits, List.length_map,eq]
    refine ⟨b, by rw [e], by omega,?_⟩
    intro j lt
    exact_mod_cast h j lt
  have g := (seek_spec (Segment.prepare_spec weight
    (xs.map (fun x : Nat => (x : ℤ)))).1 (t := t) (by omega)).1.unique lift
  exact Prod.mk.inj g

end Resources.SignedHit

namespace Examples.SignedHit
open Resources.SignedHit Incremental.Ordered
variable {n : Nat}

private theorem dip :
    let x : Input 4 := ⟨#v[5,-5,0,8],5⟩
    let run := fun i a y => (init true i a (n := 4) y).1.result
    run 0 0 x = (1,5) ∧ run 0 5 x = (0,5) ∧ run 1 (-2) x = (4,1) ∧
      run 0 0 ⟨#v[-1,3,0,7],2⟩ = (2,2) := by decide +kernel

private theorem both_fields :
    let peak := Sequences.OrderedSummary.summary weight
    let p := peak [5,-5]
    let q := peak [0,0]
    let r := peak [5,-1]
    p.total = q.total ∧ p.high ≠ q.high ∧
    p.high = r.high ∧ p.total ≠ r.total ∧
    (p * weight 2).high < 6 ∧ 6 ≤ (r * weight 2).high := by
  decide +kernel

private theorem after_dip :
    let x : Input 4 := ⟨#v[-2,5,0,8],3⟩
    let s := (init true 0 0 x).1
    let z := repair 0 0 s (.set 2 4)
    let u := repair 0 0 z.1 (.threshold 6)
    s.result = (2,3) ∧ z.1.result = (2,3) ∧ z.2.2 = 0 ∧ u.1.result = (3,7) := by
  decide +kernel

/-- An earlier overwrite invalidates the answer and exposes a
different prefix. The next threshold sees the same new input. -/
private theorem earlier :
    let x : Input 4 := ⟨#v[1,-4,6,3],3⟩
    let s := (init true 0 0 x).1
    let z := repair 0 0 s (.set 0 5)
    let u := repair 0 0 z.1 (.threshold 7)
    s.result = (3,3) ∧ z.1.result = (1,5) ∧ u.1.result = (3,7) := by decide +kernel

private theorem next_hit (i : Nat) (hi : i ≤ n) (a : ℤ) (x : Input n)
    (ds : List (Edit n)) (t : ℤ) :
    let op := ops true n i a
    let y := ds.foldl change x
    ∃ z, Fits (tail i y) (t-a) z ∧
      op.observe (op.replay (op.init x) (ds ++ [.threshold t])) = out i a z := by
  have spec := history_spec hi a true x (ds ++ [.threshold t])
  dsimp only at spec
  rw [List.foldl_append] at spec
  exact spec

private theorem setup_path (i : Nat) (a : ℤ) (x : Input n) (d : Edit n) :
    let z := repair i a (init true i a x).1 d
    z.2.1 ≤ 3 * Nat.clog 2 (n-i) + 1 ∧ z.2.2 ≤ 8*(3 * Nat.clog 2 (n-i) + 1) + 1 :=
  path_bounds a x d (init true i a x).1.result (Segment.prepare_spec _ _)

private theorem natural (xs : List ℕ) (t : ℕ) :
    let u := Segment.prepare weight (xs.map (fun x : Nat => (x : ℤ)))
    let v := Segment.prepare Resources.FirstHitScan.Edited.Balanced.weight xs
    let z := Resources.FirstHitScan.Edited.Balanced.seek v (t+1)
    u.effect.high = u.effect.total ∧ (seek u (↑(t+1 : ℕ))).steps = z.steps ∧
      (seek u (↑(t+1 : ℕ))).amount = z.amount := by
  refine ⟨?_,nat_seek xs (t+1) (by omega)⟩
  rw [(Segment.prepare_spec _ _).1.effect_eq]
  exact nonnegative xs

def startup (n i : Nat) :=
  let m := n-i
  let j := m-1
  2*n+i+3*m+3*max 1 (m+j)+2*m+8*j

def charge (d : Edit n) (nodes : Nat) :=
  match d with
  | .threshold _ => 1
  | .set _ _ => 5 + if nodes = 0 then 0 else 4+15*(nodes-1)

def bill (name : String) (i : Nat) (a : ℤ) (x : Input n) (ds : List (Edit n)) :
    Except String String := do
  let (fast,c) := init true i a x
  let (short,k) := init false i a x
  unless fast.result == short.result && short.result == meaning i a x do throw name
  let mut w := x
  let mut u := fast
  let mut v := short
  let mut tot := k+5
  let mut stop := tot
  let mut tree := c+5+startup n i
  let mut skipped := 0
  let mut updates := 0
  for d in ds do
    w := change w d
    let z := fresh i a w
    let (t,p,q) := repair i a u d
    let (s,_,r) := repair i a v d
    unless t.result == s.result && s.result == out i a z && t.input.rows == w.rows &&
        s.input.rows == w.rows && t.input.threshold == w.threshold &&
        s.input.threshold == w.threshold && (r == 0) == (q == 0) do throw name
    u := t
    v := s
    tot := tot+1+z.cost+5
    let guard := match d with | .threshold _ => 1 | .set _ _ => 4
    stop := stop+guard+2+if r == 0 then 0 else r+3
    tree := tree+charge d p+2+if q == 0 then 0 else q+3
    if r == 0 then skipped := skipped+1
    updates := updates+p
  return s!"{name} {[ds.length,skipped,updates,startup n i,tot,stop,tree]}"

def trials : Except String (List String) := do
  let x : Input 64 := ⟨Vector.ofFn (fun i => if i.val%2 = 0 then 3 else -2),16⟩
  let wave : List (Edit 64) := [.threshold 34,.threshold 16]
  let early : List (Edit 64) := [.set 0 (-3),.set 0 3]
  let late : List (Edit 64) := [.set 61 11,.set 61 (-2)]
  let many := fun (ds : List (Edit 64)) => (List.replicate 16 ds).flatten
  return [
    ← bill "dip" 0 0 (n := 4) ⟨#v[5,-5,0,8],5⟩ [.threshold 6,.threshold 5],
    ← bill "short" 0 0 (n := 4) ⟨#v[-2,5,0,8],3⟩ [.set 2 4,.threshold 6],
    ← bill "offset" 2 (-1) (n := 4) ⟨#v[4,4,-3,2],1⟩ [.set 0 0,.threshold (-1),.threshold 2],
    ← bill "empty" 4 0 (n := 4) ⟨#v[1,1,1,1],5⟩ [.threshold 0,.set 2 5],
    ← bill "pair" 0 0 x wave,
    ← bill "waves" 0 0 x (many wave),
    ← bill "early" 0 0 x (many early),
    ← bill "late" 0 0 x (many late),
    ← bill "now" 0 16 x (many late),
    ← bill "mixed" 0 0 x (many (late++wave++early))]

def display : IO Unit := do
  match trials with
  | .error reason => throw (IO.userError reason)
  | .ok rows => for row in rows do IO.println row

end Examples.SignedHit
