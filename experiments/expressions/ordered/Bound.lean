import Repeated
import Examples.WordLookup

namespace Ordered
open ScopedFamily Applications.Parallel.PrefixDAG

theorem maximum (w : Network n) (p : Port n) :
    p.run (fun _ => 1) 0 (w.run (fun _ => 1) 0 Nat.add) ≤ 2^n := by
  induction w with
  | empty =>
    cases p with
    | input => exact le_rfl
    | one => exact Nat.zero_le _
    | gate i => exact Fin.elim0 i
  | @push k w a b ih =>
    rw [pow_succ]
    cases p with
    | input => exact Nat.one_le_iff_ne_zero.mpr (by simp)
    | one => exact Nat.zero_le _
    | gate i =>
      induction i using Fin.lastCases with
      | last =>
        simp only [Port.run, Network.run, Fin.lastCases_last]
        rw [Nat.mul_two]
        exact Nat.add_le_add (ih a) (ih b)
      | cast i =>
        simp only [Port.run, Network.run, Fin.lastCases_castSucc]
        have e := ih (.gate i)
        simp only [Port.run] at e
        omega

def nested {n : Nat} (v : Tree n) : Nat → Tree n
  | 0 => v
  | k+1 => .bind v (nested .here k)

def growth : Nat → Nat
  | 0 => 0
  | k+1 => 1 + growth k + growth k

abbrev action := IterationCost.repeated 2

theorem width (d : Nat) (u : Slot n → Nat) (v : Tree n) :
    (nested v d).read action Nat.add u = v.read action Nat.add u * 2^(growth d) := by
  induction d generalizing n with
  | zero => exact (Nat.mul_one _).symm
  | succ d ih =>
    let x := v.read action Nat.add u
    let body (z : Nat) := (nested (.here : ScopedFamily.Tree (n+1)) d).read action Nat.add (extend u z)
    change body (body (x+x)) = x * 2^(1+growth d+growth d)
    have step (z) : body z = z * 2^(growth d) := ih _ _
    rw [step, step, pow_add, pow_add, pow_one, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_two]

theorem required (d : Nat) (w : Network n) (p : Port n)
    (h : p.run (fun _ => 1) 0 (w.run (fun _ => 1) 0 Nat.add) =
       (nested (.input false) d).read action Nat.add (fun _ => 1)) :
    2^d ≤ n+1 := by
  have e := maximum w p
  rw [h, width] at e
  change 1 * 2^(growth d) ≤ 2^n at e
  rw [one_mul] at e
  have bound : growth d ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  have g : ∀ k, 2^k = growth k + 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,ih,growth]; omega
  rw [g]
  omega
