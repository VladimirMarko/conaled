import Examples.ToggleMargins
import Examples.AnchorWork

/-! Compare separate root reads with the same subtrees rejoined. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.Border
open Incremental.Ordered Examples.TransitionCodes Examples.OrderedRecognition Letter
open Examples.OddTransitions OddWork RecognitionWork DirectWork
variable {r : Nat} [NeZero r]

def fee (t : Piece r) (i : Option Nat) (joins : Nat) : Bill :=
  let b := match i with
    | none => OddWork.initial t
    | some j => along t j
  let free := Anchor.avoid Anchor.leftZero i t
  ⟨b.cost+joins-11*free,b.allocated-2*free,b.records⟩

def shape (p : Parts r) :=
  let base := fun n => directBill SparseWork.sparse n {}
  base p.before.size + base p.middle.size + base p.after.size

def collect (p : Parts r) :=
  let atStart := fun (t : Piece r) => fee t none (t.size-1)
  ((atStart p.before).plus (atStart p.middle)).plus (atStart p.after)

def combined (p : Parts r) := p.before.join (p.middle.join p.after)

def reads (p : Parts r) (s : Fin (r*2)) :=
  let a := applyMask p.before.effect s
  let b := applyMask p.middle.effect a
  lookup s p.before.effect + lookup a p.middle.effect + lookup b p.after.effect

def setup (w : List Letter) :=
  let l := w.idxOf advance
  let m := (w.drop l).length
  let h := (w.drop l).reverse.idxOf advance
  2*l+2 + l + m + 2*m + (2*h+2) + 1 + 2*l + 3*(m-h) + 3

def cost (p : Parts r) (z : Nat × Letter) : Nat × Bill × Nat := Id.run do
  let k := p.before.size
  let m := p.middle.size
  let (route,t,i) :=
    if z.1 < k then (2,p.before,z.1)
    else if z.1-k < m then (5,p.middle,z.1-k)
    else (6,p.after,z.1-k-m)
  let v := Segment.replace emit z.2 t i
  let b := fee v.tree (some i) v.joins
  return (route+3,{b with cost:=b.cost+4+11*v.joins},v.joins)

def compare (name : String) (s : Fin (r*2)) (xs : List Letter) (ps : List (Nat × Letter)) :
    Except String String := do
  let old ← Anchor.compare name s xs ps
  let init := start (r:=r) xs
  let construct := collect init
  let mut t := combined init
  let pre := fee t none (init.before.size-1 + (init.middle.size-1) + (init.after.size-1) + 2)
  let mut fused := pre
  let mut depth := 0
  let mut visits := lookup s t.effect
  unless applyMask t.effect s == init.read s do throw "combined"
  let mut p := init
  let mut w := xs
  let mut route := 0
  let mut joins := 0
  let mut inside := 0
  let mut online : Bill := {}
  let mut probes := reads p s
  for (i,a) in ps do
    let (h,b,j) := cost p (i,a)
    if p.before.size ≤ i && i < p.before.size + p.middle.size then inside := inside+1
    route := route+h
    online := online.plus b
    joins := joins+j
    p := p.edit (i,a)
    w := w.set i a
    unless p.read s == w.foldl (lamps r).next s do throw name
    probes := probes+reads p s
    let v := Segment.replace emit a t i
    depth := depth+v.joins
    t := v.tree
    unless applyMask t.effect s == p.read s do throw "rejoined"
    fused := fused.plus (fee t (some i) v.joins)
    visits := visits+lookup s t.effect
  unless init.read s == xs.foldl (lamps r).next s do throw "snapshot"
  let base := setup xs + shape init
  let rebuilt := base+14-16+fused.cost+12*ps.length+11*depth+3*visits
  let total := base+construct.cost+route+online.cost+24*ps.length+3*probes
  return s!"{old} {[init.before.size,init.middle.size,init.after.size,setup xs,construct.allocated,online.allocated,inside,route,joins,probes,total]} {[pre.allocated,fused.allocated,depth,visits,rebuilt]}"

def test (r : Nat) [NeZero r] : Except String (List String) := do
  let run := compare (r := r)
  let half := (List.replicate 64 [advance,reset]).flatten
  let blank := List.replicate 128 Letter.keep
  let ends := (List.replicate 64 [(0,reset),(511,reset),(0,Letter.keep),(511,Letter.keep)]).flatten
  let offset (xs : List Letter) := (xs.set 1 reset).set 510 reset
  let a := offset (blank++half++blank++blank)
  let b := offset (blank++blank++half++blank)
  let flipAt := fun j => (List.replicate 32 [(j,advance),(j,Letter.keep)]).flatten
  return [
    ← run "offsets" 0 a ends,
    ← run "mirror" 0 b ends,
    ← run "reverse" 0 a.reverse ends,
    ← run "new" 0 a (flipAt 0),
    ← run "inside" 0 a ((List.replicate 32 [(192,reset),(192,advance)]).flatten),
    ← run "blank" 0 blank (flipAt 32),
    ← run "corner" 0 [Letter.keep,advance,reset] [(0,advance)]]

def display : IO Unit := do
  for check in [test 4,test 4096] do
    match check with
    | .error e => throw (IO.userError e)
    | .ok rows => for row in rows do IO.println row

end Examples.Border
