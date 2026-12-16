import Examples.SparseTransitions
import Examples.DirectWork

/-! Count event cells on the prepared tree and each new path.
Compare full states of both representations and suffix replay. -/
namespace Examples.SparseWork
open SparseTransitions Examples.OrderedRecognition Letter Examples.TransitionCodes
open Incremental.Ordered RecognitionWork DirectWork DirectTransitions
variable {r : Nat} [NeZero r]

def charge (a b : Nat) := 2*a + 4*b

def initial : Tree r → Nat
  | .node _ _ l u => charge (cells l) (cells u) + initial l + initial u
  | t => cells t

def along : Tree r → Nat → Nat × Nat
  | .node _ _ l u,i =>
    let z := if i < l.size then along l i else along u (i-l.size)
    (z.1 + charge (cells l) (cells u), z.2 + (cells l + cells u))
  | t,_ => (cells t,cells t)

def sparse : Price := ⟨2,3,6⟩

def compare (name : String) (s : Fin (r*2)) (xs : List Letter) (ps : List (Nat × Letter)) :
    Except String String := do
  let n := xs.length
  let m := lamps r
  let mut w : Vector Letter n := ⟨xs.toArray,by simp [n]⟩
  let mut dense := Segment.prepare (@lamp r _) xs
  let mut t := Segment.prepare (@events r _) xs
  let mut v := Suffix.init m s w
  let mut c : Counts := {}
  let slots := retained t
  let prep := initial t
  let mut online := 0
  let mut allocated := 0
  let mut visits := cells t
  let ok := fun y z a b => applyEvents y s == a && applyLamp z s == a && a == b
  unless ok t.effect dense.effect v[n] (w.foldl m.next s) do throw "initial"
  for (i,a) in ps do
    if h : i < n then
      let k := Segment.replace events a t i
      let d := Segment.replace lamp a dense i
      let z := Suffix.replay m w v ⟨i,h⟩ a
      w := w.set i a
      v := z.states
      dense := d.tree
      t := k.tree
      unless k.joins == d.joins && ok t.effect dense.effect v[n] (w.foldl m.next s) do throw name
      let fee := along t i
      online := online + fee.1
      allocated := allocated + fee.2
      visits := visits + cells t
      c := { c with
        edits := c.edits+1
        joins := c.joins+k.joins
        steps := c.steps+(z.stop-i), stops := c.stops+z.converged.toNat}
    else throw "bad index"
  let u := directBill sparse n c + prep + online + 3*visits
  let wide := directBill (priceLamp r) n c
  let suffix := (costs n (r*2) c)[1]?.getD 0
  let fixed := directBill (priceLamp r) n {}
  let pre := directBill sparse n {} + prep + 3*(xs.countP (· == advance))
  return s!"{name} {[r,n,c.edits,c.joins,slots,allocated,prep,online,visits,pre,fixed,u,wide,suffix]}"

def test (r : Nat) [NeZero r] : Except String (List String) := do
  let run := compare (r := r)
  let plain := List.replicate 256 keep
  let cycle := (List.replicate 128 [advance,reset]).flatten
  let erased := List.replicate 256 advance
  let shifted := List.replicate 16 [(0,reset),(0,advance)] |>.flatten
  return [
    ← run "early" 0 plain (switchAt 0),
    ← run "late" 0 plain (switchAt 255),
    ← run "shift" 0 cycle shifted,
    ← run "full" 0 (List.replicate r [advance,reset]).flatten shifted,
    ← run "cancel" 0 erased (switchAt 0)]

def showAll : IO Unit := do
  for check in [test 4, test 65, test 4096] do
    match check with
    | .error e => throw (IO.userError e)
    | .ok lines => for line in lines do IO.println line

private theorem double (s : Fin (4*2)) :
    applyEvents (events advance * events advance) s = s ∧
    (events advance * events advance : Events 4) ≠ 1 := by
  have h : ∀ i : Fin (4*2), applyEvents (events advance * events advance) i = i := by
    decide +kernel
  exact ⟨h s, fun eq => by
    have : (2 : Nat) = 0 := congrArg (fun a => a.flips.length) eq
    contradiction⟩

private theorem crossing :
    applyEvents (events reset * events advance) (2 : Fin (4*2)) = 1 ∧
    applyEvents (events advance * events reset) (2 : Fin (4*2)) = 0 ∧
    ((events reset * events reset * events reset * events reset * events advance :
      Events 4).flips = [0]) := by
  decide +kernel

private theorem edited (w : List Letter) (s : Fin (65*2)) (ps : List (Nat × Letter)) :
    let op := observe events (fun a => (lamps 65).nullable (applyEvents a s))
    op.observe (op.replay (op.init w) ps) =
      (lamps 65).run s (ps.foldl (substitutions Letter).update w) :=
  events_history s w ps

private theorem convert (w : List Letter) (s : Fin (65*2)) (i : Nat) (a : Letter) :
    let z := (Segment.replace events a (Segment.prepare (@events 65 _) w) i).tree
    applyEvents z.effect s =
      applyLamp (Segment.prepare lamp (w.set i a)).effect s ∧
    retained z ≤ ((w.set i a).countP (· == advance)) * z.height := by
  have h := ((Segment.prepare_spec (@events 65 _) w).1.replace a i).1
  exact ⟨SparseTransitions.switch h s,(storage h).trans_eq (congrArg (· * _) (cell_count h))⟩

private theorem rebuild_thresholds (pairs : Nat) :
    (3268291 + pairs * 8762 < 294913 + pairs * 74002 ↔ 46 ≤ pairs) ∧
    (3268291 + pairs * 8762 < pairs * 74002 ↔ 51 ≤ pairs) := by
  omega

end Examples.SparseWork
