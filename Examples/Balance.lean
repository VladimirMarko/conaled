import Applications.Durability.Trade
import Examples.PairedRetry
import Examples.RetryMemory

/-! Compare three policies on the same journal and requested ranks. -/

namespace StyleRepair.Publication.Restart.Maintenance.Budget.Balance
open Durability Durability.Publication Journal Handoff Suffix RetryChoice Evolution

private theorem unchanged (xs : List Request) :
    let u := Policy.run 64 (Counter.choose (cap := 20) rfl Trade.step) ⟨boot,0⟩ xs
    let z := Handoff.run spec (.first [saved prior]) (xs.map Request.action)
    u.1 = z.1.map some ∧ ∀ k, read u.2.image k = some (inspectFull z.2 k) :=
  Policy.simulates _ _ (valid_rebuild (initial_holds _)) (.first [saved prior]) xs

private theorem cost {i : Image} {xs : List Request} {es : List Nat}
    (h : List.Forall₂ (Stable 64 i) xs es) (size : length i = 31) :
    Counter.cost (cap := 20) rfl Trade.step 64 ⟨i,0⟩ xs = Trade.price 31 (0 : Fin 21) es :=
  Counter.counter_cost rfl Trade.step h size (0 : Fin 21)

private theorem fixed {i : Image} {xs : List Request} {e k : Nat}
    (h : List.Forall₂ (Stable 64 i) xs (List.replicate (k+1) e)) (size : length i = 31) :
    2*Counter.cost (cap := 20) rfl Trade.step 64 ⟨i,0⟩ xs ≤ 5*(e+1 + optimum e k 32) := by
  rw [cost h size]
  exact (Trade.thirds (t := 31) (by decide)).1 e k

private theorem changing {i : Image} {xs : List Request} {es : List Nat}
    (h : List.Forall₂ (Stable 64 i) xs es) (size : length i = 31)
    (cap : ∀ e ∈ es, e < 31) :
    3*Counter.cost (cap := 20) rfl Trade.step 64 ⟨i,0⟩ xs ≤ 8*(xs.length+min es.sum 32) := by
  rw [cost h size,h.length_eq]
  exact (Trade.thirds (t := 31) (by decide)).2 es cap

private theorem jump {S : Type} [DecidableEq S] (rule : Nat → S → Option S) (s : S)
    (g : ∀ k, 2*charged (rule 4) 4 32 s (k+1) ≤ 5*(5+optimum 4 k 32)) :
    82 ≤ bill 31 rule s (List.replicate 4 4 ++ [30,30]) :=
  Trade.forced rule (p := 2) (q := 3) (m := 4) g (by decide) (by decide)

private theorem ratio {i : Image} {xs : List Request} {es : List Nat}
    (h : List.Forall₂ (Stable 64 i) xs es) (size : length i = 31)
    (cap : ∀ e ∈ es, e ≤ 30) :
    35*Counter.cost (cap := 20) rfl Trade.step 64 ⟨i,0⟩ xs ≤
      86*(xs.length+min es.sum (es.headD 0 + 32)) := by
  rw [cost h size,h.length_eq]
  exact Trade.worst31 es cap

private theorem tight :
    Trade.price 31 (0 : Fin 21) [0,20,30] = 86 ∧ 3 + min (0+20+30) (0+32) = 35 := by
  decide

private theorem no_better {S : Type} [DecidableEq S] (rule : Nat → S → Option S) (s : S)
    (better : ∀ es : List Nat, (∀ e ∈ es, e ≤ 30) → es ≠ [] →
      35 * bill 31 rule s es <
        86 * (es.length + min es.sum (es.headD 0 + 32))) : False := by
  obtain ⟨es,ok,ne,_,w⟩ := Trade.adversary31 rule s
  exact Nat.not_lt_of_ge w (better es ok ne)

def rows : Except String (List (List Nat)) := do
  let some (j,_) := trial 64 .fixed (burst 9 0) | throw "missing sample"
  let mut result := []
  for es in [List.replicate 80 0,List.replicate 20 1,List.replicate 21 1,List.replicate 80 1,
      List.replicate 10 2,List.replicate 11 2,List.replicate 7 3,List.replicate 3 7,
      [21],[20,30],[0,20,30],[0,30,30],List.replicate 4 4 ++ [30,30],
      List.replicate 6 5 ++ [30,30],Memory.descending,Memory.descending.reverse] do
    let requests := es.map hot
    unless length j.image == 31 && es.all (fun e =>
        (observe 64 j.image (hot e).action).2 == e+1) do throw "mismatched ranks"
    let exactRow ← row 31 0 j.image requests
    let some base := exactRow.getLast? | throw "empty bill"
    let paired := Pair.cost (t := 31) (cap := 15) rfl 64 ⟨j.image,0⟩ requests
    let charge := Counter.cost (cap := 20) rfl Trade.step 64 ⟨j.image,0⟩ requests
    unless charge == Trade.price 31 (0 : Fin 21) es do throw "threshold mismatch"
    result := [es.length,es.headD 0,es.sum,base,paired,charge,
      es.length+min es.sum (es.headD 0+32)] :: result
  return result.reverse

def display : IO Unit := do
  match rows with
  | .error reason => throw (IO.userError reason)
  | .ok rs => for row in rs do IO.println s!"{row}"

end StyleRepair.Publication.Restart.Maintenance.Budget.Balance
