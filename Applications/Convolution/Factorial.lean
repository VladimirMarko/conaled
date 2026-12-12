import Applications.Convolution.Finite
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Factorial scaling from Cauchy coefficients to raw derivatives works over
any semiring. Its inverse is valid up to the last required factorial unit. -/
noncomputable section
namespace Convolution.Factorial
open Finset Multiplicative
variable {R : Type*} [Semiring R]

def binomial (f g : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), (n.choose k : R) * (f (n - k) * g k)

def cauchy (f g : ℕ → R) (n : ℕ) : R :=
  Finite.convolution (f ∘ toAdd) (g ∘ toAdd) (ofAdd n)

theorem cauchy_eq (f g : ℕ → R) (n : ℕ) :
    cauchy f g n = ∑ k ∈ range (n + 1), f (n-k) * g k := by
  unfold cauchy Finite.convolution
  refine sum_bij' (fun p _ => p.2.toAdd) (fun k _ => (ofAdd (n-k), ofAdd k)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_mulAntidiagonal] at hp
    change p.1.toAdd + p.2.toAdd = n at hp
    exact mem_range.mpr (by omega)
  · intro k hk
    rw [mem_mulAntidiagonal]
    exact congrArg ofAdd (Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hk)))
  · intro p hp
    rw [mem_mulAntidiagonal] at hp
    change p.1.toAdd + p.2.toAdd = n at hp
    rw [← hp, Nat.add_sub_cancel]
    rfl
  · intros; rfl
  · intro p hp
    rw [mem_mulAntidiagonal] at hp
    change p.1.toAdd + p.2.toAdd = n at hp
    rw [← hp, Nat.add_sub_cancel]
    rfl

def raw (f : ℕ → R) (n : ℕ) : R := n.factorial * f n

/-- Only use the inverse law at orders where the factorial is a unit. -/
def normalize (f : ℕ → R) (n : ℕ) : R := Ring.inverse (n.factorial : R) * f n

theorem raw_cauchy (f g : ℕ → R) (n : ℕ) :
    raw (cauchy f g) n = binomial (raw f) (raw g) n := by
  rw [raw, cauchy_eq, mul_sum, binomial]
  refine sum_congr rfl fun k hk => ?_
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  unfold raw
  rw [← h, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, mul_assoc,
    (Nat.cast_commute k.factorial _).eq]
  simp only [mul_assoc]
  rw [(Nat.cast_commute k.factorial (g k)).eq]

variable {N n : ℕ}

def UnitsThrough (R : Type*) [Semiring R] (N : ℕ) : Prop :=
  ∀ n ≤ N, IsUnit (n.factorial : R)

/-- Centrality follows from that of natural scalars at every retained order.
The multiplication proof below can even move the factorials before inversion. -/
theorem inverse_commute (h : UnitsThrough R N) (hn : n ≤ N) (a : R) :
    Commute (Ring.inverse (n.factorial : R)) a := by
  apply (h n hn).mul_left_cancel
  rw [← mul_assoc, Ring.mul_inverse_cancel _ (h n hn), one_mul, ← mul_assoc,
    (Nat.cast_commute n.factorial a).eq, mul_assoc, Ring.mul_inverse_cancel _ (h n hn), mul_one]

theorem normalize_raw (h : UnitsThrough R N) (f : ℕ → R) (hn : n ≤ N) :
    normalize (raw f) n = f n := by
  rw [normalize, raw, ← mul_assoc, Ring.inverse_mul_cancel _ (h n hn), one_mul]

theorem raw_normalize (h : UnitsThrough R N) (f : ℕ → R) (hn : n ≤ N) :
    raw (normalize f) n = f n := by
  rw [raw, normalize, ← mul_assoc, Ring.mul_inverse_cancel _ (h n hn), one_mul]

theorem normalize_binomial (h : UnitsThrough R N) (f g : ℕ → R) (hn : n ≤ N) :
    normalize (binomial f g) n = cauchy (normalize f) (normalize g) n := by
  rw [← normalize_raw h (cauchy _ _) hn, normalize, normalize, raw_cauchy]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [raw_normalize h f ((Nat.sub_le n k).trans hn), raw_normalize h g (hk'.trans hn)]

theorem rational_units (R : Type*) [Semiring R] [Algebra ℚ R] (N : ℕ) : UnitsThrough R N := by
  intro n _
  simpa using (isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial : ℚ) ≠ 0)).map (algebraMap ℚ R)

theorem normalize_all (h : ∀ n : ℕ, IsUnit (n.factorial : R)) (f g : ℕ → R) :
    normalize (binomial f g) = cauchy (normalize f) (normalize g) := by
  funext n
  exact normalize_binomial (N := n) (fun i _ => h i) f g le_rfl

theorem normalize_zero : normalize (0 : ℕ → R) = 0 := by
  funext n
  simp [normalize]

theorem raw_zero : raw (0 : ℕ → R) = 0 := by
  funext n
  simp [raw]

theorem normalize_add (f g : ℕ → R) : normalize (f + g) = normalize f + normalize g := by
  funext n
  simp [normalize, mul_add]

theorem raw_add (f g : ℕ → R) : raw (f + g) = raw f + raw g := by
  funext n
  simp [raw, mul_add]

def unit : ℕ → R := Finite.unit ∘ ofAdd

theorem cauchy_unit (f : ℕ → R) : cauchy f unit = f := by
  funext n
  exact Finite.unit_right (f ∘ toAdd) (ofAdd n)

theorem unit_cauchy (f : ℕ → R) : cauchy unit f = f := by
  funext n
  exact Finite.unit_left (f ∘ toAdd) (ofAdd n)

theorem raw_unit : raw (unit : ℕ → R) = unit := by
  funext n
  cases n <;> simp [raw, unit, Finite.unit]

theorem normalize_unit : normalize (unit : ℕ → R) = unit := by
  funext n
  cases n <;> simp [normalize, unit, Finite.unit]

/-- Prefix agreement suffices, even if later factorials are nonunits. -/
theorem restrict_mul {M : ℕ} (h : UnitsThrough R N) (hm : M ≤ N)
    {f g f' g' : ℕ → R} (hf : ∀ i ≤ M, f i = f' i) (hg : ∀ i ≤ M, g i = g' i)
    (hn : n ≤ M) :
    normalize (binomial f g) n = cauchy (normalize f') (normalize g') n := by
  rw [normalize_binomial h f g (hn.trans hm), cauchy_eq, cauchy_eq]
  refine sum_congr rfl fun k hk => ?_
  unfold normalize
  rw [hf _ ((Nat.sub_le n k).trans hn), hg k ((Nat.le_of_lt_succ (mem_range.mp hk)).trans hn)]

theorem normalize_restrict (f : ℕ → R) (N : ℕ) :
    normalize (fun n => if n ≤ N then f n else 0) =
      fun n => if n ≤ N then normalize f n else 0 := by
  funext n
  by_cases h : n ≤ N <;> simp [normalize, h]

theorem raw_restrict (f : ℕ → R) (N : ℕ) :
    raw (fun n => if n ≤ N then f n else 0) =
      fun n => if n ≤ N then raw f n else 0 := by
  funext n
  by_cases h : n ≤ N <;> simp [raw, h]

theorem unit_binomial (f : ℕ → R) : binomial unit f = f := by
  funext n
  rw [binomial, sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))]
  · simp [unit, Finite.unit]
  · intro k hk hne
    have h : ofAdd (n-k) ≠ 1 := by
      change n - k ≠ 0
      have := mem_range.mp hk
      omega
    simp only [unit, Function.comp_apply, Finite.unit, ite_eq_right h, zero_mul, mul_zero]

theorem binomial_unit (f : ℕ → R) : binomial f unit = f := by
  funext n
  rw [binomial, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [unit, Finite.unit]
  · intro k _ hne
    have h : ofAdd k ≠ 1 := hne
    simp [unit, Finite.unit, h]

end Convolution.Factorial
