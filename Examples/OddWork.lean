import Examples.OddTransitions
import Examples.SparseWork

/-! Compare canonical sparse masks with occurrence lists, dense masks
and suffix replay. Count intermediate translation and merge cells. -/
namespace Examples.OddWork
open OddTransitions Examples.OrderedRecognition Letter Examples.TransitionCodes
open Incremental.Ordered RecognitionWork DirectWork
variable {r : Nat} [NeZero r]

abbrev Tree (r : Nat) := Segment Letter (OddMask r)

structure Bill where
  cost : Nat := 0
  allocated : Nat := 0
  records : Nat := 0

def Bill.plus (a b : Bill) : Bill :=
  ⟨a.cost+b.cost,a.allocated+b.allocated,a.records+b.records⟩

/-- Charge both input reads, each comparison and each newly consed entry.
The remainder at exhaustion is shared. -/
def pay : List (Fin r) → List (Fin r) → Bill
  | [],_ | _,[] => {}
  | x::xs,y::ys =>
    if x < y then (pay xs (y::ys)).plus ⟨4,1,0⟩
    else if y < x then (pay (x::xs) ys).plus ⟨5,1,0⟩
    else (pay xs ys).plus ⟨4,0,0⟩
termination_by xs ys => xs.length + ys.length

def charge (a b z : OddMask r) : Bill :=
  let n := b.flips.length
  let m := (b.flips.filter (wrap a.move)).length
  (pay a.flips (translate a.move b.flips)).plus
    ⟨11*n+2*m,2*n+m,z.flips.length⟩

def leaf (x : OddMask r) : Bill :=
  ⟨x.flips.length,x.flips.length,x.flips.length⟩

def initial : Tree r → Bill
  | .node _ z l u => ((charge l.effect u.effect z).plus (initial l)).plus (initial u)
  | t => leaf t.effect

def along : Tree r → Nat → Bill
  | .node _ z l u,i =>
    let t := if i < l.size then along l i else along u (i-l.size)
    (charge l.effect u.effect z).plus t
  | t,_ => leaf t.effect

def lookup (s : Fin (r*2)) (z : OddMask r) :=
  min z.flips.length (z.flips.idxOf s.divNat + 1)

def compare (name : String) (s : Fin (r*2)) (xs : List Letter) (ps : List (Nat × Letter)) :
    Except String String := do
  let n := xs.length
  let m := lamps r
  let mut w : Vector Letter n := ⟨xs.toArray,by simp [n]⟩
  let mut dense := Segment.prepare (@DirectTransitions.lamp r _) xs
  let mut t := Segment.prepare (@emit r _) xs
  let mut v := Suffix.init m s w
  let mut c : Counts := {}
  let slots := (initial t).records
  let prep := initial t
  let mut online : Bill := {}
  let mut last := slots
  let mut visits := lookup s t.effect
  let ok := fun y z a b => applyMask y s == a && DirectTransitions.applyLamp z s == a && a == b
  unless ok t.effect dense.effect v[n] (w.foldl m.next s) do throw "initial"
  for (i,a) in ps do
    if h : i < n then
      let k := Segment.replace emit a t i
      let d := Segment.replace DirectTransitions.lamp a dense i
      let z := Suffix.replay m w v ⟨i,h⟩ a
      w := w.set i a
      v := z.states
      dense := d.tree
      t := k.tree
      unless k.joins == d.joins && ok t.effect dense.effect v[n] (w.foldl m.next s) do throw name
      let fee := along t i
      online := online.plus fee
      last := (initial t).records
      visits := visits + lookup s t.effect
      c := { c with
        edits := c.edits+1
        joins := c.joins+k.joins
        steps := c.steps+(z.stop-i), stops := c.stops+z.converged.toNat}
    else throw "bad index"
  let u := directBill SparseWork.sparse n c + prep.cost + online.cost + 3*visits
  let pre := directBill SparseWork.sparse n {} + prep.cost +
    3*lookup s (Segment.prepare emit xs).effect
  let other ← SparseWork.compare name s xs ps
  return s!"{other} {[slots,last,prep.allocated,online.allocated,visits,pre,u]}"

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

private theorem states (s : Fin (65*2)) (w : List Letter) (es : List (Nat × Letter)) :
    let input := es.foldl (substitutions Letter).update w
    let whole := observe emit (fun a => applyMask a s)
    let answer := observe emit (fun a => (lamps 65).nullable (applyMask a s))
    whole.observe (whole.replay (whole.init w) es) =
        (transition (lamps 65) input).get s ∧
      answer.observe (answer.replay (answer.init w) es) = (lamps 65).run s input :=
  ⟨full_history s w es, recognition s w es⟩

private theorem after_edit (w : List Letter) (s : Fin (4*2)) (i : Nat) (a : Letter) :
    let t := (Segment.replace emit a (Segment.prepare (@emit 4 _) w) i).tree
    applyMask t.effect s =
      DirectTransitions.applyLamp (Segment.prepare DirectTransitions.lamp (w.set i a)).effect s :=
  OddTransitions.switch (((Segment.prepare_spec _ _).1.replace _ _).1) s

private theorem one_start :
    let x : OddMask 4 := ⟨0,[1],by simp [Strict]⟩
    run x (0,0) = run 1 (0,0) ∧ run x (0,1) = run 1 (0,1) ∧
      run x (1,0) ≠ run 1 (1,0) := by decide +kernel

private theorem periodic :
    let cycle : OddMask 4 := emit advance * emit reset
    cycle^8 = 1 ∧ cycle^4 ≠ 1 ∧
      (emit reset * emit advance : OddMask 4) ≠ emit advance * emit reset := by
  intro cycle
  refine ⟨exact_action.mpr ?_,fun h => ?_,fun h => ?_⟩
  · unfold cycle
    decide +kernel
  · have g := exact_action.mp h 0
    unfold cycle at g
    revert g
    decide +kernel
  · have g := exact_action.mp h 0
    revert g
    decide +kernel

private theorem crossing (x y : OddMask 5) (k : Fin 5) :
    Strict (cancel x.flips (translate x.move y.flips)) ∧
      (k ∈ cancel x.flips (translate x.move y.flips) ↔
        ¬ (k ∈ x.flips ↔ k-x.move ∈ y.flips)) := by
  have h := rotated x.move y.strict
  exact ⟨strict_cancel x.strict h, by rw [mem_cancel k x.strict h,mem_translate]⟩

private theorem cut :
    translate (2 : Fin 5) [0,2,3,4] = [0,1,2,4] ∧
    cancel [0,2,4] (translate (2 : Fin 5) [0,2,3,4]) = [1] := by decide +kernel

private theorem switch_prices (pairs : Nat) :
    (5374 + pairs * 286 < pairs * 416 ↔ 42 ≤ pairs) ∧
    (6849 + pairs * 416 < pairs * 2478 ↔ 4 ≤ pairs) ∧
    (3268291 + pairs * 8762 < pairs * 123126 ↔ 29 ≤ pairs) := by omega

end Examples.OddWork
