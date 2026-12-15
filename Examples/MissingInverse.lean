import Examples.FinitePower
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import SquareKit.FirstOrderSupport

/-! A monoid expression at one variable is a power. Recovering inversion
therefore needs a common positive exponent across the intended groups. -/
open FirstOrderCompiler FirstOrderCompiler.Representation FinitePower
namespace MissingInverse

/-- Includes repeated variables reached through shared bindings. -/
def exponent (t : Term Symbol [.base] .base) : Nat := eval countOps t ((), 1)

theorem by_power {A : Type} [Monoid A] (t : Term Symbol [.base] .base) (x : A) :
    eval ops t ((), x) = x ^ exponent t := by
  have h : Preserves countOps ops (fun n : Nat => x ^ n) := by
    intro _ _ s v
    cases s
    · exact pow_zero x
    · exact pow_add x v.1 v.2
  have e : x ^ exponent t = eval ops t ((), x ^ 1) := natural_realize t _ _ _ _ _ h 1
  rw [pow_one] at e
  exact e.symm

abbrev Cycle (k : Nat) := Multiplicative (Fin (k+2))

def step (k n : Nat) : Cycle k := Multiplicative.ofAdd (Fin.ofNat (k+2) n)

theorem step_power (k n : Nat) : step k 1 ^ n = step k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    apply Multiplicative.toAdd.injective
    apply Fin.ext
    exact (Nat.add_mod n 1 (k+2)).symm

theorem different (k : Nat) : step k 1 ^ k ≠ (step k 1)⁻¹ := by
  intro bad
  have h : step k (k+1) = 1 := by rw [← step_power, pow_succ, bad, inv_mul_cancel]
  have e := congrArg (fun x : Cycle k => x.toAdd.val) h
  change (k+1) % (k+2) = 0 at e
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_self _)] at e
  omega

theorem no_finite_term :
    ¬ ∃ t : Term Symbol [.base] .base,
      ∀ (G : Type) [Group G] [Fintype G] (x : G), eval ops t ((), x) = x⁻¹ := by
  rintro ⟨t, h⟩
  let k := exponent t
  exact different k ((by_power t (step k 1)).symm.trans (h (Cycle k) (step k 1)))

def candidate : Nat → Term Symbol [.base] .base
  | 0 => .prim .point .unit
  | n+1 => .prim .join (.pair (candidate n) (.var .here))

theorem denotes (n : Nat) {A : Type} [Monoid A] (x : A) :
    eval ops (candidate n) ((), x) = x ^ n := by
  induction n with
  | zero => exact (pow_zero x).symm
  | succ n ih =>
    change eval ops (candidate n) ((), x) * x = _
    rw [ih, pow_succ]

def Admits (C : (G : Type) → [Group G] → Prop) (t : Term Symbol [.base] .base) : Prop :=
  ∀ (G : Type) [Group G], C G → ∀ x : G, eval ops t ((), x) = x⁻¹

theorem implements {G : Type} [Group G] (k : Nat) (x : G) (h : x ^ (k+1) = 1) :
    eval ops (candidate k) ((), x) = x⁻¹ := by
  rw [denotes]
  exact eq_inv_of_mul_eq_one_left ((pow_succ x k).symm.trans h)

theorem criterion (C : (G : Type) → [Group G] → Prop) :
    (∃ t, Admits C t) ↔ ∃ k : Nat, ∀ (G : Type) [Group G], C G → ∀ x : G, x ^ (k+1) = 1 := by
  constructor
  · rintro ⟨t, h⟩
    refine ⟨exponent t, fun G _ i x => ?_⟩
    rw [pow_succ, ← by_power t x, h G i x, inv_mul_cancel]
  · rintro ⟨k, h⟩
    refine ⟨candidate k, fun G _ i x => ?_⟩
    exact implements k x (h G i x)

theorem for_table {G : Type} [Group G] [Fintype G] (x : G) :
    eval ops (candidate ((Fintype.card G).factorial - 1)) ((), x) = x⁻¹ := by
  apply implements
  rw [Nat.sub_add_cancel (Nat.factorial_pos _)]
  exact mul_left_cancel ((idem x).trans (mul_one (power x)).symm)

theorem unique_inverse {A : Type} [Monoid A] (i j : A → A)
    (l : ∀ x, i x * x = 1) (r : ∀ x, x * j x = 1) : i = j := by
  funext x
  exact left_inv_eq_right_inv (l x) (r x)

theorem no_expansion (i : Cap 1 → Cap 1) (r : ∀ x, x * i x = 1) : False := by
  have h := congrArg size (r (clip 1 1))
  change min 1 (1 + size _) = 0 at h
  omega

theorem preserves_inverse {A B : Type} [Group A] [Group B] (f : A → B)
    (h : Preserves ops ops f) (x : A) : f (x⁻¹) = (f x)⁻¹ :=
  map_inv ({ toFun := f, map_one' := h .point (), map_mul' := fun a b => h .join (a, b) } : A →* B) x

inductive Extended : Ty → Ty → Type where
  | old {a b : Ty} : Symbol a b → Extended a b
  | inverse : Extended .base .base

def retain : Support.Policy Extended
  | _, _, .old _ => true
  | _, _, .inverse => false

def demand : Term Extended [.base] .base := .prim .inverse (.var .here)

theorem unrestricted : Support.check retain demand = false := rfl

variable {A : Type} [Monoid A]

def expand (f : A → A) : Algebra Extended A
  | _, _, .old s, x => ops s x
  | _, _, .inverse, x => f x

def Valid (f : A → A) : Prop := (∀ x, f x * x = 1) ∧ (∀ x, x * f x = 1)

theorem determined (f g : A → A) (l : Valid f) (r : Valid g) (x : A) :
    eval (expand f) demand ((), x) = eval (expand g) demand ((), x) :=
  congrFun (unique_inverse f g l.1 r.2) x

theorem inverse_valid {G : Type} [Group G] : Valid (Inv.inv : G → G) :=
  ⟨inv_mul_cancel, mul_inv_cancel⟩

def cancel : Term Extended [.base] .base :=
  .prim (.old .join) (.pair demand (.var .here))

theorem rejection : Support.check retain cancel = false := rfl

theorem recover_unit {f : A → A} (h : Valid f) (x : A) :
    eval (expand f) cancel ((), x) = eval ops (candidate 0) ((), x) := h.1 x

end MissingInverse
