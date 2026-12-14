import GuardCost

namespace HistoryBlocks
open Branches

/-- Count one visit per source node and budget one inspection of every
available frame at a branch. Charge even skipped arms. -/
def charge (m : Policy) : {n : Nat} → P n → Nat → Nat
  | _, .branch _ p q, h =>
    let k := match m with | .path => h+1 | .adjacent => 1
    charge m p k + charge m q k + 1 + h
  | _, .seq p q, h =>
    let k := match m with | .path => h | .adjacent => 0
    charge m p k + charge m q (match m with | .path => h+1 | .adjacent => 0) + 1
  | _, .alt p q, h =>
    let k := match m with | .path => h | .adjacent => 0
    charge m p k + charge m q k + 1
  | _, _, _ => 1

theorem path_charge (p : P n) (h limit : Nat) (ok : h + nodes p ≤ limit) :
    charge .path p h ≤ nodes p * (limit + 1) := by
  induction p generalizing h with
  | branch _ p q ih jh =>
    simp only [charge, nodes, Nat.add_mul, Nat.one_mul] at *
    have := ih (h+1) (by omega)
    have := jh (h+1) (by omega)
    omega
  | seq p q ih jh =>
    simp only [charge, nodes, Nat.add_mul, Nat.one_mul] at *
    have := ih h (by omega)
    have := jh (h+1) (by omega)
    omega
  | alt p q ih jh =>
    simp only [charge, nodes, Nat.add_mul, Nat.one_mul] at *
    have := ih h (by omega)
    have := jh h (by omega)
    omega
  | _ => simp [charge, nodes]

theorem local_charge (p : P n) (h : Nat) (ok : h ≤ 1) :
    charge .adjacent p h ≤ nodes p * 2 := by
  induction p generalizing h with
  | branch _ p q ih jh =>
    have := ih 1 (by decide)
    have := jh 1 (by decide)
    simp only [charge, nodes]
    omega
  | seq p q ih jh | alt p q ih jh =>
    have := ih 0 (by decide)
    have := jh 0 (by decide)
    simp only [charge, nodes]
    omega
  | _ => exact Nat.le_succ 1

end HistoryBlocks
