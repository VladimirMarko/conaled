import Examples.PairedRetry
import Examples.RetryMemory

/-! Hold the paid prefix and actual retry ranks fixed across four readers. -/
namespace StyleRepair.Publication.Restart.Maintenance.Budget.Pair
open Durability Durability.Publication Journal Handoff Suffix RetryChoice Evolution

private theorem all_replies (xs : List Request) :
    let u := Policy.run 64 (choose (t := 31) (cap := 15) rfl) ⟨boot,0⟩ xs
    let z := Handoff.run spec (.first [saved prior]) (xs.map Request.action)
    u.1 = z.1.map some ∧ ∀ k, read u.2.image k = some (inspectFull z.2 k) :=
  projected _ (valid_rebuild (initial_holds _)) (.first [saved prior]) xs

private theorem at_sixteen (e q : Nat) :
    Paired.price 31 0 (List.replicate (q+1) e) ≤ 2*(e+1+optimum e q 32) := by
  rw [Paired.price,bill_replicate]
  exact Paired.stable 31 (by decide) e q

private theorem on_mixed {i : Image} {xs : List Request} {es : List Nat}
    (h : List.Forall₂ (Stable 64 i) xs es) (size : length i = 31)
    (bound : ∀ e ∈ es, e < 31) :
    cost (t := 31) (cap := 15) rfl 64 ⟨i,0⟩ xs ≤ 3*(xs.length + min es.sum 32) :=
  mixed _ (by decide) h size fun _ he => by have := bound _ he; omega

private theorem loss :
    Paired.price 31 0 [0,30,30] = 96 ∧ 3 + min (0+30+30) 32 = 35 :=
  ⟨Paired.large_jump 31 (by decide), rfl⟩

private theorem any_reader {S : Type} [DecidableEq S] (rule : Nat → S → Option S)
    (s : S) (safe : Twice (rule 5) 5 32 s) :
    104 ≤ bill 31 rule s (List.replicate 6 5 ++ [30,30]) :=
  Paired.forced 31 rule (by decide) safe (m := 6) (by decide)

private theorem above_twenty_nine_tenths :
    let xs := List.replicate 60 60 ++ [3600,3600]
    let early := xs.length + 60 + 3602
    30*early < 10*Paired.price 3601 0 xs + early :=
  Paired.sharp_mixed (Paired.step 3601) 10 60 (by decide) (by decide)
    (Paired.stable 3601 (by decide) 60)

def rows : Except String (List (List Nat)) := do
  let some (j,_) := trial 64 .fixed (burst 9 0) | throw "missing sample"
  let mut result := []
  for es in [List.replicate 42 0, List.replicate 42 1, List.replicate 15 2, List.replicate 16 2,
      List.replicate 55 2, List.replicate 42 3,List.replicate 42 9,
      Memory.descending.dropLast,Memory.descending,Memory.descending.reverse,[0,30,30],[1,30,30],List.replicate 6 5 ++ [30,30],
      [2,3,2,3,2,3,2,3,2,3,2,3,30],[30,1,1,1,0,2]] do
    let requests := es.map hot
    unless length j.image == 31 && es.all (fun e =>
        (observe 64 j.image (hot e).action).2 == e+1) do throw "mismatched ranks"
    let exactRow ← row 31 0 j.image requests
    let coarse ← row 7 3 j.image requests
    let some bill := exactRow.getLast? | throw "empty bill"
    let some b := coarse.getLast? | throw "empty coarse bill"
    let charge := cost (t := 31) (cap := 15) rfl 64 ⟨j.image,0⟩ requests
    unless charge == Paired.price 31 0 es do throw "pair mismatch"
    result := [es.length,es.headD 0,es.sum,varying 15 31 0 es,
      bill,b,charge,es.length+min es.sum (es.headD 0+32)] :: result
  return result.reverse

def display : IO Unit := do
  match rows with
  | .error reason => throw (IO.userError reason)
  | .ok rs => for row in rs do IO.println s!"{row}"

end StyleRepair.Publication.Restart.Maintenance.Budget.Pair
