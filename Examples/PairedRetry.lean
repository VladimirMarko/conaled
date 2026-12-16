import Applications.Durability.PairedCredit
import Examples.RetryBudget

/-! Project through the same journal and charge the realized selector steps. -/
namespace StyleRepair.Publication.Restart.Maintenance.Budget.Counter
open Durability Durability.Publication Journal Handoff Suffix RetryChoice

variable {states t cap period : Nat} (fit : states = cap+1) (rule : Nat → Fin states → Option (Fin states))

def choose (s : Saved cap) (tested : Nat) : Change cap :=
  if tested = 0 then .set 0
  else match rule (tested-1) (s.units.cast fit.symm) with
    | some i => .set (i.cast fit)
    | none => .stage

def cost (period : Nat) (s : Saved cap) : List Request → Nat
  | [] => 0
  | a::as =>
    let u := Policy.next period (choose fit rule) s a
    max 1 u.tested + chargeOne s.units (length s.image) u.attempted + cost period u.root as

variable {i : Image} {xs : List Request} {es : List Nat}

theorem indexed (h : List.Forall₂ (Stable period i) xs es) :
    cost fit rule period ⟨flush i,0⟩ xs = es.length := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    rw [cost]
    simp only [Policy.next,first.indexed,choose,ite_true,applyChoice,first.success,chargeOne,ih]
    simp [Nat.add_comm]

theorem counter_cost (h : List.Forall₂ (Stable period i) xs es) (size : length i = t)
    (c : Fin states) :
    cost fit rule period ⟨i,c.cast fit⟩ xs = bill t rule c es := by
  induction h generalizing c with
  | nil => rfl
  | @cons a e xs es first rest ih =>
    rw [cost,bill]
    simp only [Policy.next,first.tail,choose,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,
      applyChoice,first.success,ite_true,Fin.cast_cast,Fin.cast_refl,size]
    cases u : rule e c with
    | none => simp [u,indexed fit rule rest,chargeOne]; omega
    | some j =>
      simp [u,chargeOne,ih]
      simp only [eq_comm (a := j) (b := c)]
      omega

end StyleRepair.Publication.Restart.Maintenance.Budget.Counter

namespace StyleRepair.Publication.Restart.Maintenance.Budget.Pair
open Durability Durability.Publication Journal Handoff Suffix RetryChoice

variable {t cap period : Nat} (fit : (t+1)/2 = cap+1)

abbrev choose := Counter.choose fit (Paired.step t)
abbrev cost := Counter.cost fit (Paired.step t)

theorem projected {s : Owner} {j : Saved cap} {v : Reference} (h : Valid j.image s)
    (rep : Handoff.Represents s v) (xs : List Request) :
    let u := Policy.run period (choose fit) j xs
    let z := Handoff.run spec v (xs.map Request.action)
    u.1 = z.1.map some ∧ ∀ k, read u.2.image k = some (inspectFull z.2 k) :=
  Policy.simulates period (choose fit) h rep xs

variable {i : Image} {xs : List Request} {es : List Nat}

theorem indexed (h : List.Forall₂ (Stable period i) xs es) :
    cost fit period ⟨flush i,0⟩ xs = es.length :=
  Counter.indexed fit (Paired.step t) h

theorem cost_eq (h : List.Forall₂ (Stable period i) xs es) (size : length i = t)
    (c : Paired.Slot t) :
    cost fit period ⟨i,c.cast fit⟩ xs = Paired.price t c es :=
  Counter.counter_cost fit (Paired.step t) h size c

theorem mixed (pos : 0 < t) (h : List.Forall₂ (Stable period i) xs es) (size : length i = t)
    (bound : ∀ e ∈ es, e ≤ t+1) :
    cost fit period ⟨i,0⟩ xs ≤ 3*(xs.length + min es.sum (t+1)) := by
  rw [h.length_eq]
  exact (cost_eq fit h size (Paired.start t pos)).le.trans (Paired.changing t pos es bound)

end StyleRepair.Publication.Restart.Maintenance.Budget.Pair
