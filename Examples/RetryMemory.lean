import Applications.Durability.RetryMemory
import Examples.RetryBudgetWork

/-! Compare a counted deadline with charging the observed excess on
actual ranks in the same retained directory. -/

namespace StyleRepair.Publication.Restart.Maintenance.Budget.Memory
open Durability Durability.Publication RetryChoice

private theorem fifteen (f : Fin 15 → Option (Fin 15)) (s : Fin 15) :
    ¬Twice f 2 32 s := by
  have size : HoldsAtMost (Fin 15) 15 := by
    intro n g h
    simpa using Fintype.card_le_of_injective g (show Function.Injective g from fun _ _ => h _ _)
  exact fun h => absurd (sharp f 15 31 size h) (by decide)

private theorem sixteen (n e : Nat) :
    varying 15 31 0 (List.replicate (n+1) e) ≤ 2*(e+1+optimum e n 32) := by
  rw [uniform]
  exact sufficient 15 31 (by decide) (by decide) e n

private theorem changing (k : Nat) :
    ∃ m, let xs := blocks m m
         let t := 2^m*2+1
         (∀ e ∈ xs, e+1 ≤ t) ∧ xs.head? = some (2^m) ∧
           k*(xs.length+2^m+(t+1)) < varying (2^m) t 0 xs := by
  obtain ⟨m,a,b⟩ := unbounded k
  exact ⟨m,fun _ h => attainable h,a,b⟩

def descending := 2 :: (List.range 14).map (fun n => 30/(n+2)) ++ [30]

private theorem surprise :
    varying 15 31 0 descending = 161 ∧ spend 32 0 descending ≤ 3*50 := by decide

def rows : Except String (List (List Nat)) := do
  let some (j,_) := trial 64 .fixed (burst 9 0) | throw "missing sample"
  let mut result := []
  for es in [List.replicate 42 1, List.replicate 15 2, List.replicate 16 2,
      List.replicate 54 2, List.replicate 55 2, List.replicate 42 3, List.replicate 42 9,
      descending.dropLast,descending] do
    let requests := es.map hot
    unless es.all (fun e => (observe 64 j.image (hot e).action).2 == e+1) do
      throw "mismatched ranks"
    let exactRow ← row 31 0 j.image requests
    let coarse ← row 7 3 j.image requests
    let some bill := exactRow.getLast? | throw "empty bill"
    unless bill == spend 32 0 es do throw "budget mismatch"
    let some b := coarse.getLast? | throw "empty coarse bill"
    result := [es.length,es.headD 0,es.sum,varying 14 31 0 es,varying 15 31 0 es,
      bill,b,es.length+min es.sum (es.headD 0+32)] :: result
  return result.reverse

def display : IO Unit := do
  match rows with
  | .error reason => throw (IO.userError reason)
  | .ok rs => for row in rs do IO.println s!"{row}"

end StyleRepair.Publication.Restart.Maintenance.Budget.Memory
