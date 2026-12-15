import SquareKit.FirstOrderRepresentation
import Prices

namespace ScopedSharing.Fast

open FirstOrderCompiler SquareKit.Author Resources.FoldCompiler StackMachine

theorem doubles (t : Term (SquareKit.FiniteTheory.Op binarySig) Γ a)
    (ρ : Val Nat (context Γ)) :
    rank (a := a) (eval (binaryMeaning Nat Nat.add) t ρ) ≤
      rank (a := context Γ) ρ * 2 ^ bodyCost (fun _ => 1) t := by
  induction t with
  | var v => rw [bodyCost, pow_zero, Nat.mul_one]; exact lookup_rank v ρ
  | unit => exact Nat.zero_le _
  | fst t ih => exact (le_max_left _ _).trans (ih ρ)
  | snd t ih => exact (le_max_right _ _).trans (ih ρ)
  | pair p b ih jh =>
    rw [bodyCost]
    apply max_le
    · exact (ih ρ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact (jh ρ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
  | letE p b ih jh =>
    rw [bodyCost, pow_add, ← Nat.mul_assoc]
    exact (jh (ρ,eval (binaryMeaning Nat Nat.add) p ρ)).trans
      (Nat.mul_le_mul_right _ (max_le (Nat.le_mul_of_pos_right _ (by positivity)) (ih ρ)))
  | prim p t ih =>
    cases p with
    | call name h =>
      have e : name = named 0 twoInputs := List.mem_singleton.mp h
      subst name
      rw [bodyCost, pow_add, ← Nat.mul_assoc]
      simp only [pow_one, Nat.mul_two]
      exact Nat.add_le_add ((le_max_left _ _).trans (ih ρ)) ((le_max_right _ _).trans (ih ρ))

theorem lengths (t : BinaryCode) (x y : List Bool) :
    (binaryValue _ (· ++ ·) t x y).length = binaryValue _ Nat.add t x.length y.length := by
  apply Representation.natural_realize t _ _ (binaryMeaning (List Bool) (· ++ ·))
    (binaryMeaning Nat Nat.add) List.length _ (x,y)
  intro a b p u
  cases p with
  | call name h =>
    have e : name = named 0 twoInputs := List.mem_singleton.mp h
    subst name
    exact List.length_append

open ScopedFamily IterationCost

def size (k : Nat) : Nat → Nat
  | 0 => 4
  | i+1 => (k+2) * size k i + 2

theorem add_count (k v s : Nat) :
    (repeated k).eval Nat.add s (fun y => y + v) = s+s+k*v := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; rfl
  | succ k ih => rw [repeated, Recipe.eval, ih, Nat.succ_mul, Nat.add_assoc]

theorem outer_count (k i : Nat) :
    (repeated i).eval Nat.add 2
      (fun v => (repeated k).eval Nat.add (v+1) (fun y => y + v)) = size k i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [repeated, Recipe.eval, ih, add_count, size, Nat.add_mul, Nat.two_mul]
    omega

theorem output (k : Nat) : binaryValue Nat Nat.add (emit false k nested) 1 1 = size k k := by
  exact (emit_value Nat.add false k nested ((),1,1)).trans (outer_count k k)

theorem size_lower (k i d : Nat) (h : 2^d ≤ k+2) :
    2^(2+i*d) ≤ size k i := by
  induction i with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | succ i ih =>
    rw [size, Nat.succ_mul, ← Nat.add_assoc, pow_add, Nat.mul_comm]
    exact (Nat.mul_le_mul h ih).trans (Nat.le_add_right _ _)

/-- Even matching a single pair of singleton inputs forces this cost. -/
theorem lower (t : BinaryCode) (k d : Nat) (h : 2^d ≤ k+2)
    (ok : binaryValue _ (· ++ ·) t [false] [true] =
      binaryValue _ (· ++ ·) (emit false k nested) [false] [true]) :
    2 + k*d ≤ bodyCost (fun _ => 1) t := by
  have e := congrArg List.length ok
  have eq := (lengths t [false] [true]).symm.trans (e.trans (lengths (emit false k nested) [false] [true]))
  have b := doubles t ((),1,1)
  change binaryValue Nat Nat.add t 1 1 ≤ 1 * _ at b
  rw [Nat.one_mul] at b
  have step : size k k ≤ _ := ((eq.trans (output k)).symm.le).trans b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((size_lower k k d h).trans step)


theorem bill_bounds (m : Nat) :
    2 ^ bill 1 0 m ≤ m+1 ∧ m+1 < 2 ^ (bill 1 0 m + 1) ∧
    bill 1 1 m ≤ 2 * bill 1 0 m ∧ bill 17 9 m ≤ 26 * bill 1 0 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [bill]
    | succ k =>
      have ⟨h1,h2,h3,h4⟩ := ih (k/2) (by omega)
      rw [pow_succ] at h2
      simp only [bill]
      split <;> simp only [Nat.add_zero,pow_succ] <;> omega

theorem budget (m : Nat) : ∃ d, 2 ^ d ≤ m+1+2 ∧ 3 + bill 1 1 m ≤ 3 * d := by
  have ⟨h,u,b,_⟩ := bill_bounds m
  by_cases large : 3 ≤ bill 1 0 m
  · exact ⟨bill 1 0 m, by omega, by omega⟩
  have bound : 2 ^ (bill 1 0 m + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  have small : m ≤ 6 := by omega
  interval_cases m
  · exact ⟨1, by decide, by norm_num [bill]⟩
  · exact ⟨2, by decide, by norm_num [bill]⟩
  · exact ⟨2, by decide, by norm_num [bill]⟩
  · exact ⟨2, by decide, by norm_num [bill]⟩
  · exact ⟨2, by decide, by norm_num [bill]⟩
  · exact ⟨3, by decide, by norm_num [bill]⟩
  · exact ⟨3, by decide, by norm_num [bill]⟩

theorem competitive (m : Nat) (c : BinaryCode)
    (ok : binaryValue _ (· ++ ·) c [false] [true] =
      binaryValue _ (· ++ ·) (emit false (m+1) nested) [false] [true]) :
    bodyCost (fun _ => 1) (emitFast (m+1)) ≤ 3 * bodyCost (fun _ => 1) c := by
  obtain ⟨d,h,b⟩ := budget m
  have lo := Nat.mul_le_mul_left 3 (lower c (m+1) d h ok)
  have cost := fast_calls Nat.add m []
  rw [Traversal.calls_compile] at cost
  rw [cost]
  have bound := Nat.mul_le_mul_left (m+1) b
  rw [Nat.mul_left_comm (m+1) 3] at bound
  omega

end ScopedSharing.Fast
