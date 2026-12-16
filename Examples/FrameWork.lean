import Applications.Incremental.Matching.Frame
import Examples.PacketWork

/-! Cold reader prices for raw lengths and repeated records. -/

namespace Examples.FrameWork
open Incremental.Matching Incremental.Matching.Delay Examples.MatchingWork Examples.DelayWork PacketWork
variable {n : Nat}

private theorem agreements (l u : Bag n) (frames : List (Frame n)) :
    let d := load false l u
    let x := bags l u
    let ps := frames.map Frame.raw
    let v := stream (lower cross) (3*n/4) d (Frame.send d.scratch frames)
    Correct (ps.foldl submit x) v.1 ∧ v.2 = oracle x ps :=
  Frame.delivered (load_ok false l u) frames

private theorem advance (l u : Bag n) (p : Frame n) :
    let d := load false l u
    receive (lower cross) (3*n/4) d ⟨(group d.scratch p.raw).2,p.size⟩ =
      fire (lower cross) (fun _ _ => Frame.move n p.size) d p.raw :=
  Frame.step (load_ok false l u) p

private theorem prices (l u : Bag n) (fs : List (Frame n)) (c : Nat)
    (base : 9*Frame.records fs + 10*fs.length ≤ c) :
    let d := load false l u
    let exactBill := onlinePaid false (bounded (3*n/4)) d (fs.map Frame.raw)
    Frame.runCost d fs ≤ exactBill + 4*Frame.excess fs ∧
    9*(c + Frame.runCost d fs + 2*fs.length) ≤ 13*(c + exactBill) :=
  ⟨Frame.regret (load_ok false l u) fs, Frame.with_delivery (load_ok false l u) fs c base⟩

private theorem fixed (l u : Bag n) (ps : List (Batch n)) (c : Nat)
    (base : 21*(widths (bags l u) ps).sum ≤ c) :
    let d := load false l u
    let optimal := onlinePaid false (bounded (3*n/4)) d ps
    24*(c + onlinePaid false (fun _ _ => .compact) d ps) ≤
      25*(c + optimal + 2 + 3*(widths (bags l u) ps).length) := by
  have h := Frame.direct_bound (load_ok false l u) ps c base
  dsimp only
  omega

def compare (name : String) (ps : List (Batch n)) : Except String String := do
  let d := load false ([] : Bag n) []
  let packets := encode d.scratch ps
  let y ← measure name [] [] d ps packets (packets.map (dispatch (3*n/4)))
  let frames := ps.map fun p => (⟨p,p.length,rfl⟩ : Frame n)
  let mut z := d
  let mut bill := 0
  let mut x := Vector.ofFn (profile ([] : Bag n) [])
  let mut mistakes := 0
  let mut volume := 0
  let t := 3*n/4
  let received := Frame.send d.scratch frames
  unless received.length == ps.length do throw "missing frame"
  for p in ps, f in received do
    let (ref,o) := reference x p
    let (new,response) := receive (lower cross) t z f
    unless response == o && inspect new ref && new.downstream == o.2.1 do throw name
    let k := f.groups.length
    volume := volume+k
    if o.1 && k != 0 then
      if k ≤ t && t < f.size then mistakes := mistakes+1
      bill := bill + price n k z.live (fromSize t f.size z.live f.groups)
    x := ref
    z := new
  let r := Frame.records frames
  let b := ps.length
  let common := y.base + 9*r + volume + b
  let selectFee := 2+3*y.active
  let exactBill := common + y.chosen + selectFee
  let rawBill := common + bill + selectFee + 2*b
  unless bill == Frame.runCost d frames && 9*rawBill ≤ 13*exactBill &&
      bill ≤ y.chosen + 4*(r-volume) do throw "regret"
  return s!"{name} {[b,r,volume,y.active,mistakes,common,common+y.direct,common+y.scan,exactBill,exactBill+volume+b,rawBill]}"

def stress (d : Nat) [NeZero (4*d)] : List (Batch (4*d)) :=
  let q : Batch (4*d) := List.replicate (3*d+1) (0,(1,1))
  (List.replicate d [q, q.map fun a => (a.1,-a.2)]).flatten

private theorem limiting (k : Nat) :
    ∃ d : Nat, let exactCost := 54*d*d + 128*d + 7
               let rawCost := 78*d*d + 124*d + 7
               0 < d ∧ 13*exactCost < 9*rawCost + exactCost/(k+1) := by
  let d := 12*(k+1)
  refine ⟨d,by dsimp [d];omega,?_⟩
  have h : (548*d+29)*(k+1) ≤ 54*d*d + 128*d + 7 := by
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc 54]
    have ds : d*d = 12*(d*(k+1)) := by
      rw [show d*d = d*(12*(k+1)) from rfl,Nat.mul_left_comm]
    omega
  have z := (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr h
  rw [Nat.mul_assoc 54,Nat.mul_assoc 78] at *
  omega

def rows : Except String (List String) := do
  let pos : Batch 64 := [(0,(1,1))]
  let dense := (List.finRange 64).map (·,((1,1) : Counts))
  let undo (p : Batch 64) := p.map fun a => (a.1,-a.2)
  let pair (p : Batch 64) := [p,undo p]
  let short := (List.replicate 5 (pair pos)).flatten
  let burst := List.replicate 12 pos ++ [dense] ++ List.replicate 12 (undo pos) ++ [undo dense]
  let copies := (List.replicate 64 pos).flatten
  let hidden := (List.replicate 24 (pos ++ undo pos)).flatten ++ pos
  return [
    ← compare "empty" [undo pos,[],pos ++ undo pos],
    ← compare "rejected" [undo dense,dense],
    ← compare "sparse" (alternating pos),
    ← compare "dense" (alternating dense),
    ← compare "mixed" [undo pos,dense,[],pos ++ undo pos,undo dense,pos],
    ← compare "bursts" (burst ++ burst),
    ← compare "helpful" (short ++ pair dense),
    ← compare "repeat" (pair copies ++ pair dense),
    ← compare "cancel" (pair hidden ++ pair dense),
    ← compare "zero" [copies ++ undo copies,undo copies,[],undo dense],
    ← compare "edge" [dense.take 48,dense.take 49],
    ← compare "padded" [dense.take 48 ++ pos,dense.take 49],
    ← compare "stress1" (stress 1),
    ← compare "stress4" (stress 4),
    ← compare "stress16" (stress 16),
    ← compare "stress64" (stress 64)]

def display : IO Unit := do
  match rows with
  | .error msg => throw (IO.userError msg)
  | .ok lines => for line in lines do IO.println line

end Examples.FrameWork
