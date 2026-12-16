import Applications.Incremental.Matching.PairCount
import Examples.PacketWork

/-! Compare validation in pairs with ordinary raw and grouped size fields. -/

namespace Examples.PairWork
open Incremental.Matching Incremental.Matching.Delay Examples.MatchingWork Examples.DelayWork
variable {n : Nat}

private theorem agrees (l u : Bag n) (ps : List (Batch n)) :
    let d := load false l u
    let v := Pairs.readAll (lower cross) (3*n/8) d (Pairs.sendGroups d.scratch ps)
    Correct (ps.foldl submit (bags l u)) v.1 ∧ v.2 = oracle (bags l u) ps :=
  Pairs.delivered (load_ok false l u) ps

private theorem cost (l u : Bag n) (ps : List (Batch n)) :
    let b := Pairs.bills (load false l u) ps
    let setup := 13*n+7*(l.length+u.length)+2*l.length+5
    30*(setup+b.1) ≤ 31*(setup+b.2) :=
  Pairs.total_le _ _ _

private theorem raw_selector (m : Nat) :
    ∃ n : Nat, let exactBill := 9*n*n+42*n+7
               0 < n ∧ 25*exactBill < 24*(12*n*n+35*n+5) + exactBill/(m+1) := by
  obtain ⟨n,pos,h⟩ := Pairs.obstruction (fun n r => decide (3*n/4 < r)) m
  refine ⟨n,pos,?_⟩
  simpa [show 3*n/4 < n by omega] using h

private theorem failed (d : Device n) (q : Batch n)
    (h : (Pairs.audit (Pairs.validKey d) q).1 = false) :
    (Pairs.audit (Pairs.validKey d) q).2 = (Pairs.visits (Pairs.validKey d) q - 1)/2 :=
  Pairs.audit_rejected _ _ h

def compare (name : String) (ps : List (Batch n)) : Except String String := do
  let d := load false ([] : Bag n) []
  let packets := encode d.scratch ps
  let t := 3*n/4
  let y ← PacketWork.measure name [] [] d ps packets (packets.map (dispatch t))
  let grouped := Pairs.sendGroups d.scratch ps
  let mut x := Vector.ofFn (profile ([] : Bag n) [])
  let mut z := d
  let mut inc := 0
  let mut bad := 0
  let mut work := 0
  let mut rawBill := 0
  let mut count := 0
  let mut checked := 0
  let mut gap := 0
  unless grouped.length == ps.length do throw "missing"
  for p in ps, q in grouped, packet in packets do
    let (ref,o) := reference x p
    let a := Pairs.audit (Pairs.validKey z) q
    let c := Pairs.visits (Pairs.validKey z) q
    let (state,response) := Pairs.reader (lower cross) (3*n/8) z q
    unless q == packet.groups && response == o && inspect state ref &&
        state.downstream == o.2.1 && a.1 == o.1 && !state.live do throw name
    unless a.1 || a.2 == (c-1)/2 do throw "failed count"
    checked := checked+c
    count := count+q.length
    if n ≥ 16 then inc := inc+a.2
    if o.1 && !q.isEmpty then
      let k := q.length
      unless a.2 == k/2 && c == k do throw "pairs"
      let amount := if n < 16 || a.2 ≤ 3*n/8 then 4*k else 3*n
      if amount > min (4*k) (3*n) then bad := bad+1
      work := work+amount
      rawBill := rawBill+(if p.length ≤ t then 4*k else 3*n)
    else if n ≥ 16 then gap := gap+a.2
    x := ref
    z := state
  let r := (ps.map List.length).sum
  let b := ps.length
  let setup := 13*n+5
  let common := y.base+9*r+count+b
  let fee := 2+3*y.active
  let supplied := common+y.chosen+fee
  let total := common+work+inc+(if n < 16 then 0 else fee)
  let costs := Pairs.bills d ps
  unless total == setup+costs.1 && supplied == setup+costs.2 &&
      30*total ≤ 31*supplied do throw "price"
  let totals := [common+y.direct,common+y.scan,supplied,supplied+count+b,common+rawBill+fee+2*b,total]
  return s!"{name} {[n,b,r,count,checked,inc,gap,bad]} {totals}"

def runWith (report : {m : Nat} → String → List (Batch m) → Except String String) :
    Except String (List String) := do
  let dense := (List.finRange 64).map (·,((1,1) : Counts))
  let pos : Batch 64 := [(0,(1,1))]
  let undo (p : Batch 64) := p.map fun a => (a.1,-a.2)
  let pair (p : Batch 64) := [p,undo p]
  let copies := (List.replicate 64 pos).flatten
  let hidden := dense.take 8 ++ (List.replicate 56 pos).flatten
  let late := dense.take 63 ++ [(63,(-1,-1))]
  let short := (List.replicate 5 (pair pos)).flatten
  let edge := dense.take 49
  let medium := (List.finRange 15).map (·,((1,1) : Counts))
  let narrow := (List.finRange 16).map (·,((1,1) : Counts))
  let empty : List (Batch 0) := [[]]
  return [
    ← report "empty" empty,
    ← report "small" (List.replicate 15 medium),
    ← report "boundary" (List.replicate 16 (narrow.take 13)),
    ← report "dense" (List.replicate 16 narrow),
    ← report "repeat" (List.replicate 16 (List.replicate 16 (0,(1,1)) : Batch 16)),
    ← report "prefix" (List.replicate 2 hidden),
    ← report "mixed" (pair hidden ++ pair dense),
    ← report "cancels" (pair (pos ++ undo pos) ++ [undo copies,copies,undo copies]),
    ← report "late" [late,late,undo dense],
    ← report "threshold" (pair (dense.take 48) ++ pair edge ++ pair (dense.take 50)),
    ← report "helpful" (short ++ pair dense),
    ← report "padded" (pair (edge ++ (List.replicate 15 pos).flatten) ++ pair dense),
    ← report "sparse" (alternating pos)]

def rows := runWith compare

def display : IO Unit := do
  match rows with
  | .error msg => throw (IO.userError msg)
  | .ok lines => for s in lines do IO.println s

end Examples.PairWork
