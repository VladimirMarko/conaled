import Examples.AnchoredToggles
import Examples.OutWork

/-! Compare fixed and changing coordinates under the same replacements. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.Anchor
open Incremental.Ordered Examples.OddTransitions Examples.OrderedRecognition Letter
variable {r : Nat} [NeZero r]

open OddWork Examples.TransitionCodes RecognitionWork DirectWork
abbrev Tree (r : Nat) := Segment Letter (Mask r)

def fee (a : Fin r) (xs : List (Fin r)) : Bill :=
  if a = 0 then ⟨1,0,0⟩
  else
    let n := xs.length
    let w := (xs.filter (wrap a)).length
    ⟨1+11*n+2*w,2*n+w,0⟩

def payJoin (x y z : Mask r) : Bill :=
  let a : Fin r := origin x.mark - origin z.mark
  let b : Fin r := move x.mark + origin y.mark - origin z.mark
  let c := (fee a x.flips).plus (fee b y.flips)
  let d := pay (shift a x.flips) (shift b y.flips)
  (c.plus d).plus ⟨17,0,z.flips.length⟩

def count (i : Option Nat) : Tree r → Bill
  | .node _ z l u =>
    let b := payJoin l.effect u.effect z
    match i with
    | none => (b.plus (count none l)).plus (count none u)
    | some j => b.plus (if j < l.size then count i l else count (some (j-l.size)) u)
  | t =>
    let n := t.effect.flips.length
    ⟨n+2,n,n⟩

def visits (s : Fin (r*2)) (z : Mask r) :=
  min z.flips.length (z.flips.idxOf (s.divNat-origin z.mark) + 1)

def avoid {M : Type} [Monoid M] (saved : M → M → Nat) (i : Option Nat) :
    Segment Letter M → Nat
  | .node _ _ l u =>
    let b := saved l.effect u.effect
    match i with
    | none => b+avoid saved none l+avoid saved none u
    | some j => b+(if j < l.size then avoid saved i l else avoid saved (some (j-l.size)) u)
  | _ => 0

def leftZero (x y : OddMask r) := if x.move = 0 then y.flips.length else 0

def rightZero (x y : Outgoing.Mask r) := if y.move = 0 then x.flips.length else 0

def frozenJoin (i j k x y z : Mask r) : Bill :=
  let a : Fin r := origin i.mark - origin k.mark
  let b : Fin r := move x.mark + origin j.mark - origin k.mark
  let l := fixed i x
  let u := fixed j y
  let p := (fee a l).plus (fee b u)
  (p.plus (pay (shift a l) (shift b u))).plus ⟨7,0,z.flips.length⟩

def frozen (pos : Nat) (layout now : Tree r) : Bill :=
  match layout,now with
  | .node _ k i j, .node _ z l u =>
    let p := frozenJoin i.effect j.effect k l.effect u.effect z
    p.plus (if pos < l.size then frozen pos i l else frozen (pos-l.size) j u)
  | _, t => let n := t.effect.flips.length; ⟨n,n,n⟩

def fixedVisits (s : Fin (r*2)) (layout now : Mask r) :=
  let ys := fixed layout now
  min ys.length (ys.idxOf (s.divNat-origin layout.mark) + 1)

def compare (name : String) (s : Fin (r*2)) (xs : List Letter) (ps : List (Nat × Letter)) :
    Except String String := do
  if xs.isEmpty || ps.any (fun p => p.1 ≥ xs.length) then throw "measurement range"
  let old ← OutWork.compare name s xs ps
  let first := Segment.prepare (@Anchor.emit r _) xs
  let mut t := first
  let mut entry := Segment.prepare (@OddTransitions.emit r _) xs
  let mut exit := Segment.prepare (@Outgoing.emit r _) xs
  let mut u := avoid leftZero none entry
  let mut v := avoid rightZero none exit
  let mut c : Counts := {}
  let mut w := xs
  let setup := count none first
  let mut online : Bill := {}
  let mut reads := visits s first.effect
  let mut locked : Bill := {}
  let mut fixedReads := reads
  let pre := directBill SparseWork.sparse xs.length {} + setup.cost + 3*reads+5
  for (i,a) in ps do
    let z := Segment.replace Anchor.emit a t i
    t := z.tree
    entry := (Segment.replace OddTransitions.emit a entry i).tree
    exit := (Segment.replace Outgoing.emit a exit i).tree
    w := w.set i a
    let expected := w.foldl (lamps r).next s
    unless observeMask t.effect s == expected do throw name
    let atOrigin := s.divNat - origin first.effect.mark
    let toggled := (fixed first.effect t.effect).contains atOrigin
    let bit := if toggled then s.modNat + 1 else s.modNat
    unless finProdFinEquiv (s.divNat - move t.effect.mark,bit) == expected do
      throw "pinned"
    u := u + avoid leftZero (some i) entry
    v := v + avoid rightZero (some i) exit
    online := online.plus (count (some i) t)
    locked := locked.plus (frozen i first t)
    fixedReads := fixedReads + fixedVisits s first.effect t.effect
    reads := reads + visits s t.effect
    c := { c with edits := c.edits+1, joins := c.joins+z.joins }
  unless observeMask first.effect s == xs.foldl (lamps r).next s do throw "initial"
  let cost := directBill SparseWork.sparse xs.length c + setup.cost+online.cost+3*reads+5*(c.edits+1)
  let pinned := directBill SparseWork.sparse xs.length c + setup.cost + locked.cost +
    3*fixedReads + 5*(c.edits+1)
  return s!"{old} {[setup.allocated,online.allocated,reads,pre,cost,u,v,locked.allocated,fixedReads,pinned]}"

def test (r : Nat) [NeZero r] : Except String (List String) := do
  let run := compare (r := r)
  let half := (List.replicate 64 [advance,reset]).flatten
  let blank := List.replicate 128 Letter.keep
  let mixed := blank ++ half ++ half ++ blank
  let pair := fun i => (List.replicate 16 [(i,reset),(i,Letter.keep)]).flatten
  let ends := fun k =>
    (List.replicate k [(0,reset),(511,reset),(0,Letter.keep),(511,Letter.keep)]).flatten
  return [
    ← run "prefix" 0 (blank++half) (pair 0),
    ← run "suffix" 0 (half++blank) (pair 255),
    ← run "both" 0 mixed (ends 8),
    ← run "middle" 0 (blank++half++blank++blank) (ends 8),
    ← run "lasting" 0 (blank++half++blank++blank) (ends 64),
    ← run "offsets" 0 ((blank++half++blank++blank).set 1 reset |>.set 510 reset) (ends 64),
    ← run "latePivot" 0 (blank++half) (switchAt 0),
    ← run "moved" 0 (half++half) (List.replicate 16 [(0,reset),(0,advance)]).flatten,
    ← run "retained" 0 ([advance,advance]++List.replicate 126 Letter.keep++half) (pair 2)]

def display : IO Unit := do
  for check in [test 4,test 65,test 4096] do
    match check with
    | .error e => throw (IO.userError e)
    | .ok rows => for row in rows do IO.println row

end Examples.Anchor
