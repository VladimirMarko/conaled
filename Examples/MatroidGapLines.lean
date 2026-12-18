import Applications.Matroid.RepeatedPrice
import Examples.MatroidBlockOrder

/-! # Six representatives and two variable multiplicities -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidTrellisGap
open Applications.Matroid SyndromeDecoder ColumnReduction TrellisOrder

abbrev Class := Fin 6

def check (b : Class) (j : Fin 3) : Bit :=
  if (MatroidBlockOrder.bits b).testBit j.val then 1 else 0

/-- The first two multiplicities are m = t + 2. -/
def copies (t : ℕ) (b : Class) := if b = 5 then 1 else if b < 2 then t + 2 else 2

def all := List.finRange 6

structure Line where
  width : ℕ
  start : ℕ
  slope : ℕ
  deriving DecidableEq

def line : List Class → Line
  | [] => ⟨0,0,0⟩
  | b :: bs =>
    let r := (orderedBasis check (b :: bs)).length
    let d := r + otherRank check all (b :: bs) - 3
    let e := r + otherRank check all bs - 3
    let c := line bs
    ⟨max c.width (if b = 5 then d else max d e),
      c.start + 2 * 2^d + (if b = 5 then 0 else 2 * 2^e),
      c.slope + (if b < 2 then 2 * 2^e else 0)⟩

theorem total : (orderedBasis check all).length = 3 := by decide +kernel

theorem widths (t : ℕ) (bs : List Class) :
    repeatedPrice check all (copies t) .peak bs = (line bs).width := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [repeatedPrice,ih,total,line]
    by_cases he : b = 5
    · simp [he,charge,many,copies,max_comm]
    have hp : copies t b - 1 ≠ 0 := by rw [copies,ite_eq_right he]; split <;> omega
    simp only [charge,many,hp,he,↓reduceIte]
    rw [max_comm (line bs).width,max_assoc]

theorem tests_line (t : ℕ) (bs : List Class) :
    repeatedPrice check all (copies t) .tests bs = (line bs).start + t * (line bs).slope := by
  induction bs with
  | nil => simp [repeatedPrice,line]
  | cons b bs ih =>
    rw [repeatedPrice,ih,total,line]
    have ht : t + 2 - 1 = t + 1 := by omega
    by_cases he : b = 5
    · subst b
      simp [charge,many,copies,show ¬(5 : Class) < 2 by decide]
      omega
    by_cases h : b < 2
    · simp only [charge,many,copies,he,h,↓reduceIte,ht,Nat.add_mul,Nat.one_mul,Nat.mul_add]
      omega
    simp [charge,many,copies,he,h]
    omega

/-- Two sample sizes and two slope bounds suffice for the lower envelope. -/
def bounds (xs : List Class) : Bool :=
  let a := line xs
  decide (2 ≤ a.width ∧ 66 ≤ a.start ∧ 90 ≤ a.start + 2 * a.slope ∧
    8 ≤ a.slope ∧ (a.width ≤ 2 → 12 ≤ a.slope))

theorem certificate : all.permutations'.all bounds = true := by decide +kernel

def narrow : List Class := [4,3,2,5,1,0]
def wide : List Class := [1,5,3,4,2,0]

theorem narrow_order : narrow.Perm all := by decide
theorem wide_order : wide.Perm all := by decide
theorem narrow_line : line narrow = ⟨2,66,12⟩ := by decide +kernel
theorem wide_line : line wide = ⟨3,74,8⟩ := by decide +kernel

theorem envelope (t : ℕ) {bs : List Class} (h : bs.Perm all) :
    let a := line bs
    2 ≤ a.width ∧ min (66 + 12*t) (74 + 8*t) ≤ a.start + t*a.slope ∧
      (a.width ≤ 2 → 66 + 12*t ≤ a.start + t*a.slope) := by
  have hc := List.all_eq_true.mp certificate bs (List.mem_permutations'.mpr h)
  simp only [bounds,decide_eq_true_eq] at hc
  obtain ⟨hw,hs,h₂,h₈,h₁₂⟩ := hc
  refine ⟨hw,?_,fun h => Nat.add_le_add hs (by rw [Nat.mul_comm 12]; exact Nat.mul_le_mul_left t (h₁₂ h))⟩
  by_cases ht : 2 ≤ t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ht
    have he := Nat.mul_le_mul_left u h₈
    rw [Nat.add_mul]
    omega
  interval_cases t <;> simp <;> omega

end Examples.MatroidTrellisGap
