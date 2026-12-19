import Applications.Progress.DeferredFold
import Examples.RelationalSum

/-! Calculate the balance of a prepaid queue from its no-insertion observation. -/

namespace QueueCalculation
open DeferredFold Examples.InterruptibleFIFO PartialLoop

def add (c x : Int) := c + x

theorem final_sum : (fun t : Raw => t.2 + t.1.sum) = finish add := by
  apply unique
  rintro ⟨_|⟨a,xs⟩,c⟩
  · simp [next]
  · change (c + a) + xs.sum = c + (a::xs).sum
    rw [List.sum_cons,add_assoc]

/-- Terminal observation with no insertions fixes the balance
whenever the decoder preserves the pending list. -/
theorem forced (balance : List Int → Int → Int) :
    (∀ xs c, finish add (xs,balance xs c) = c) ↔
      ∀ xs c, balance xs c = c - xs.sum := by
  rw [← final_sum]
  simp only [eq_sub_iff_add_eq]

theorem only_decoder (balance : List Int → Int → Int)
    (obs : ∀ xs c, finish add (xs,balance xs c) = c)
    (p : Policy) (s : Raw) :
    let read := fun t : Raw => (t.1,balance t.1 t.2)
    Sum.map id read (packed p s) = earn p (read s) := by
  have e : (fun t : Raw => (t.1,balance t.1 t.2)) = Examples.InterruptibleFIFO.decode id := by
    funext t
    rw [(forced balance).mp obs]
    rfl
  intro read
  unfold read
  rw [e,(forced balance).mp obs]
  exact list_accounting p s

theorem relation (t s : Raw) (p : Nat) :
    Ahead add t s p ↔ Examples.RelationalSum.Prepaid t s p := by
  have h (xs : List Int) : xs.foldl add t.2 = t.2 + xs.sum :=
    (congrFun final_sum (xs,t.2)).symm
  simp only [Ahead,h,Examples.RelationalSum.Prepaid]

open Examples.RelationalSum

theorem incompatible :
    ¬ ∃ m ≤ 1,
      Matches (Ahead add) 1 0 1 m (run total 1 (.inr jobs)) (run total m (.inr jobs)) ∧
      Matches (Ahead add) 1 3 1 m (run total 1 (.inr jobs)) (run total m (.inr paid)) := by
  rw [show Ahead add = Prepaid from funext fun t =>
    funext fun s => funext fun p => propext (relation t s p)]
  exact no_shared_tick

end QueueCalculation
