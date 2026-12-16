import Applications.Durability.Nineteen
import Examples.PairedRetry
import Examples.RetryMemory

/-! Lower bounds and a journal client at the least state count. -/
namespace StyleRepair.Publication.Restart.Maintenance.Budget.Minimum
open Durability Durability.Publication Journal Handoff Suffix RetryChoice Evolution Nineteen

private theorem four_bits {S : Type} [DecidableEq S] (r : Nat → S → Option S) (s : S)
    (size : HoldsAtMost S 16) : ¬ Safe r s := by
  intro h
  have := capacity h size
  omega

private theorem rank_three {S : Type} [DecidableEq S] (r : Nat → S → Option S) (s : S)
    (size : HoldsAtMost S 9)
    (ok : ∀ n, 35 * charged (r 2) 2 32 s (n+1) ≤ 86 * (n+1+min (2*(n+1)) 34)) :
    False := by
  have := uniform size ok
  omega

/-- Either high credit resumes from the same code. With no unit
excess remaining, its price is bounded by both exact continuations. -/
private theorem resume (es : List Nat) (h : 1 ∉ es) :
    bill 31 small 18 es ≤ min (Trade.price 31 (19 : Fin 21) es) (Trade.price 31 (20 : Fin 21) es) := by
  have e : strip es = es := List.filter_eq_self.mpr fun a ha =>
    bne_iff_ne.mpr fun eq => h (eq ▸ ha)
  have a := simulate 19 (by decide) es
  have b := simulate 20 (by decide) es
  rw [e,Nat.sub_self,mul_zero,add_zero] at a b
  exact le_min a b

private theorem mixed {i : Image} {xs : List Request} {es : List Nat}
    (h : List.Forall₂ (Stable 64 i) xs es) (size : length i = 31)
    (cap : ∀ e ∈ es, e ≤ 30) :
    35*Counter.cost (cap := 18) rfl small 64 ⟨i,0⟩ xs ≤
      86*(xs.length+min es.sum (es.headD 0+32)) := by
  have e : Counter.cost (cap := 18) rfl small 64 ⟨i,0⟩ xs = bill 31 small 0 es :=
    Counter.counter_cost rfl small h size (0 : Fin 19)
  rw [e,h.length_eq]
  exact achieves es cap

def rows : Except String (List (List Nat)) := do
  let some (j,_) := trial 64 .fixed (burst 9 0) | throw "sample"
  let mut result := []
  for es in [[0,20,30],[0,19,30],[0,18,2,30],[0,18,3,30],[18,1,2,30],
      [1,20,30],List.replicate 80 1,List.replicate 10 2,List.replicate 11 2,
      List.replicate 30 2,Memory.descending,Memory.descending.reverse] do
    let requests := es.map hot
    unless length j.image == 31 && es.all (fun e =>
        (observe 64 j.image (hot e).action).2 == e+1) do throw "rank"
    let old := Counter.cost (cap := 20) rfl Trade.step 64 ⟨j.image,0⟩ requests
    let pair := Pair.cost (t := 31) (cap := 15) rfl 64 ⟨j.image,0⟩ requests
    let new := Counter.cost (cap := 18) rfl small 64 ⟨j.image,0⟩ requests
    unless new == bill 31 small 0 es do throw "bill"
    result := [es.length,es.sum,pair,old,new,es.length+min es.sum (es.headD 0+32)]::result
  return result.reverse

def display : IO Unit := do
  match rows with
  | .error reason => throw (IO.userError reason)
  | .ok rs => for row in rs do IO.println s!"{row}"

end StyleRepair.Publication.Restart.Maintenance.Budget.Minimum
