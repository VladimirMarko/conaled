import Init

/-! Repeated lookups from one retained directory. A first tail hit
has already been paid for. At any reply boundary a reader may pay a
fixed charge once to turn the remaining hits into single fetches. -/
namespace Durability.RetryChoice

/-- Each pending retry incurs one obligatory record fetch. The
unindexed search also consumes `extra` fetches per retry. -/
def defer (extra pending : Nat) := pending + pending * extra

def buy (extra pending fee delay : Nat) := pending + delay * extra + fee

def optimum (extra pending fee : Nat) :=
  min (defer extra pending) (buy extra pending fee 0)

theorem optimal (extra pending fee : Nat) :
    (optimum extra pending fee = defer extra pending ∨
     optimum extra pending fee = buy extra pending fee 0) ∧
    optimum extra pending fee ≤ defer extra pending ∧
    ∀ delay ≤ pending, optimum extra pending fee ≤ buy extra pending fee delay := by
  unfold optimum defer buy
  simp only [Nat.zero_mul,Nat.add_zero]
  exact ⟨by omega,by omega,fun _ _ => by omega⟩

theorem buy_lt (extra pending fee : Nat) :
    buy extra pending fee 0 < defer extra pending ↔ fee < pending * extra := by
  simp [buy,defer]

/-- Stopping immediately and continuing beyond the break-even point
require opposite first decisions. A late purchase loses at least one
extra scan when the continuation has positive excess cost. -/
theorem separation {extra pending fee : Nat} (pos : 0 < fee) (long : fee < pending * extra) :
    optimum extra 0 fee < buy extra 0 fee 0 ∧
    optimum extra pending fee < defer extra pending ∧
    ∀ delay, 0 < delay → optimum extra pending fee < buy extra pending fee delay := by
  have e : 0 < extra := by
    cases extra with
    | zero => simp at long
    | succ => omega
  unfold optimum defer buy
  simp only [Nat.zero_mul,Nat.add_zero]
  refine ⟨by omega,by omega,fun delay hd => ?_⟩
  have := Nat.mul_pos hd e
  omega

/-- Include the first search on both sides. A reader that must
choose between immediate consolidation and never consolidating
loses a factor greater than k on one of two continuations whenever
the rank is at least 2k and the tail costs at least k such searches.
This compares only suffix fetches from a common retained root. -/
theorem loss {k extra fee : Nat} (rank : 2*k ≤ extra+1) (tail : k*(extra+1) ≤ fee) :
    let r := extra+1
    let q := fee+r
    k*(r + optimum extra 0 fee) < r + buy extra 0 fee 0 ∧
    k*(r + optimum extra q fee) < r + defer extra q := by
  intro r q
  have now := (optimal extra 0 fee).2.1
  have later := (optimal extra q fee).2.2 0 (Nat.zero_le _)
  simp only [defer,buy,Nat.zero_mul,Nat.add_zero] at now later
  constructor
  · rw [Nat.eq_zero_of_le_zero now,Nat.add_zero]
    simp only [buy,Nat.zero_mul,Nat.add_zero]
    have : 0 < r := Nat.succ_pos _
    exact Nat.lt_of_le_of_lt tail (by omega)
  · have upper : r + optimum extra q fee ≤ 2*q := by unfold q r at *; omega
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k upper)
    have bound := Nat.mul_le_mul_right q rank
    rw [Nat.mul_comm 2 k,Nat.mul_assoc] at bound
    unfold defer
    rw [Nat.mul_comm q extra]
    rw [Nat.add_mul,Nat.one_mul] at bound
    have : 0 < r := Nat.succ_pos _
    omega

end Durability.RetryChoice
