import Examples.Outgoing
import Examples.OddWork

/-! Compare the two orientations with the existing three baselines. -/
namespace Examples.OutWork
open Examples.Outgoing Examples.OrderedRecognition Letter Examples.TransitionCodes
open Incremental.Ordered RecognitionWork DirectWork
variable {r : Nat} [NeZero r]

abbrev Tree (r : Nat) := Segment Letter (Mask r)

def charge (x y z : Mask r) : OddWork.Bill :=
  let n := x.flips.length
  let w := (x.flips.filter (OddTransitions.wrap (-y.move))).length
  (OddWork.pay (OddTransitions.translate (-y.move) x.flips) y.flips).plus
    ⟨2+11*n+2*w,2*n+w,z.flips.length⟩

def leaf (x : Mask r) : OddWork.Bill :=
  ⟨x.flips.length,x.flips.length,x.flips.length⟩

def count (i : Option Nat) : Tree r → OddWork.Bill
  | .node _ z l u =>
    let b := charge l.effect u.effect z
    match i with
    | none => (b.plus (count none l)).plus (count none u)
    | some j => b.plus (if j < l.size then count i l else count (some (j-l.size)) u)
  | t => leaf t.effect

def visits (s : Fin (r*2)) (z : Mask r) :=
  min z.flips.length (z.flips.idxOf (s.divNat-z.move) + 1)

def conversion : OddWork.Tree r → Nat × Nat
  | .empty => (1,0)
  | .leaf _ x =>
    let n := x.flips.length
    let m := (x.flips.filter (OddTransitions.wrap (-x.move))).length
    (8+11*n+2*m,2*n+m)
  | .node _ x l u =>
    let a := conversion l
    let b := conversion u
    let n := x.flips.length
    let m := (x.flips.filter (OddTransitions.wrap (-x.move))).length
    (8+11*n+2*m+a.1+b.1,2*n+m+a.2+b.2)

def compare (name : String) (s : Fin (r*2)) (xs : List Letter) (ps : List (Nat × Letter)) :
    Except String String := do
  let other ← OddWork.compare name s xs ps
  let mut t := Segment.prepare (@emit r _) xs
  let before := Segment.prepare (@OddTransitions.emit r _) xs
  let mut converted := before.project equiv.symm.toMonoidHom
  let fee := conversion before
  unless applyMask converted.effect s == applyMask t.effect s do throw "conversion"
  let old := t
  let mut w := xs
  let mut c : Counts := {}
  let prep := count none t
  let mut online : OddWork.Bill := {}
  let mut reads := visits s t.effect
  let pre := directBill SparseWork.sparse xs.length {} + prep.cost + 3*reads
  for (i,a) in ps do
    let z := Segment.replace emit a t i
    w := w.set i a
    t := z.tree
    converted := (Segment.replace emit a converted i).tree
    let expected := w.foldl (lamps r).next s
    unless applyMask t.effect s == expected && applyMask converted.effect s == expected do
      throw "replacement"
    online := online.plus (count (some i) t)
    reads := reads + visits s t.effect
    c := { c with edits := c.edits+1, joins := c.joins+z.joins}
  unless applyMask old.effect s == xs.foldl (lamps r).next s do throw "old"
  let cost := directBill SparseWork.sparse xs.length c + prep.cost + online.cost + 3*reads
  return s!"{other} {[prep.records,(count none t).records,prep.allocated,online.allocated,reads,pre,cost,fee.1,fee.2]}"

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
    ← run "cancel" 0 erased (switchAt 0),
    ← run "tail" 0 cycle (List.replicate 16 [(255,advance),(255,reset)]).flatten,
    ← run "prefix" 0 (List.replicate 128 keep ++ cycle.take 128)
      (List.replicate 16 [(0,reset),(0,keep)]).flatten,
    ← run "suffix" 0 (cycle.take 128 ++ List.replicate 128 keep)
      (List.replicate 16 [(255,reset),(255,keep)]).flatten]

def showAll : IO Unit := do
  for check in [test 4, test 65, test 4096] do
    match check with
    | .error e => throw (IO.userError e)
    | .ok lines => for line in lines do IO.println line


private theorem fresh (s : Fin (65*2)) (w : List Letter) (edits : List (Nat × Letter)) :
    let state := observe emit (fun a => applyMask a s)
    let other := observe OddTransitions.emit (fun a => OddTransitions.applyMask a s)
    let result := state.observe (state.replay (state.init w) edits)
    result = other.observe (other.replay (other.init w) edits) ∧
    result = (transition (lamps 65) (edits.foldl (substitutions Letter).update w)).get s :=
  ⟨switched s w edits,full_history s w edits⟩

private theorem snapshot (w : List Letter) (s : Fin (4*2)) (i : Nat) (a : Letter) :
    let t := Segment.prepare (@OddTransitions.emit 4 _) w
    let u := t.project equiv.symm.toMonoidHom
    let after := (Segment.replace emit a u i).tree
    OddTransitions.applyMask t.effect s = applyMask u.effect s ∧
    applyMask after.effect s =
      (transition (lamps 4) (w.set i a)).get s := by
  intro t u after
  constructor
  · unfold u
    rw [Segment.project_effect]
    exact congrArg finProdFinEquiv (convert _ _).symm
  · have ok : u.Represents emit w := copied (Segment.prepare_spec _ _).1
    have h : after.Represents emit (w.set i a) := (ok.replace a i).1
    rw [h.effect_eq]
    refine Eq.trans (history emit (fun a => applyMask a s) (w.set i a) []).symm ?_
    exact full_history s _ []

private theorem coordinates :
    let a := (OddTransitions.emit advance * OddTransitions.emit reset : OddTransitions.OddMask 5)
    let b := (emit advance * emit reset : Mask 5)
    a.flips = [0] ∧ b.flips = [4] ∧ ∀ i, OddTransitions.applyMask a i = applyMask b i := by
  decide +kernel
end Examples.OutWork
