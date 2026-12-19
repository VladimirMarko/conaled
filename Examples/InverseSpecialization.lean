import Mathlib.Data.Fintype.Perm
import Applications.Stack.PowerProgram
import Applications.Stack.AssemblyCost
import Examples.MissingInverse
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Basic

/-! Specializing the missing inverse by a common positive exponent.
The artifact k asks for the k-th power and certifies exponent k+1. -/
namespace InverseSpecialization
open StackMachine FirstOrderCompiler FinitePower

def monoidOps : PowerProgram Symbol := ⟨.point, .join⟩

variable (G : Type) [Group G]

def Law (k : Nat) : Prop := ∀ x : G, x ^ (k+1) = 1

theorem replay {k : Nat} (h : Law G k) (x : Term Symbol Γ .base)
    (ρ : Val G (context Γ)) (s : List Ty) (z : Stack G s) :
    run ops (compileCode (monoidOps.shared x k) s) (ρ,z) = ((eval ops x ρ : G)⁻¹,z) := by
  rw [compileCode_correct, monoidOps.eval_shared ops rfl (fun _ _ => rfl)]
  exact congrArg (fun a : G => (a,z)) (eq_inv_of_mul_eq_one_left
    ((pow_succ _ _).symm.trans (h (eval ops x ρ))))

theorem relabel {H : Type} [Group H] (e : G ≃* H) (k : Nat) :
    Law G k ↔ Law H k := by
  have transport {A B : Type} [Group A] [Group B] (f : A ≃* B) (h : Law A k) :
      Law B k := by
    intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [← map_pow, h x, map_one]
  exact ⟨transport e, transport e.symm⟩

variable [Fintype G]

theorem order_law : Law G (Fintype.card G - 1) := by
  intro x
  rw [Nat.sub_add_cancel Fintype.card_pos]
  exact pow_card_eq_one

variable [DecidableEq G]

def checkLaw (k : Nat) : Bool := decide (∀ x : G, x ^ (k+1) = 1)

theorem checked (k : Nat) : checkLaw G k = true ↔ Law G k := decide_eq_true_iff

def discover : Option Nat := (List.range (Fintype.card G)).find? (checkLaw G)

theorem found : ∃ k, discover G = some k ∧ k < Fintype.card G ∧ Law G k := by
  unfold discover
  cases h : (List.range (Fintype.card G)).find? (checkLaw G) with
  | none =>
    have hp := Fintype.card_pos (α := G)
    exact False.elim (List.find?_eq_none.mp h _ (List.mem_range.mpr
      (show Fintype.card G - 1 < Fintype.card G by omega))
      ((checked G _).mpr (order_law G)))
  | some k =>
    exact ⟨k, rfl, List.mem_range.mp (List.mem_of_find?_eq_some h),
      (checked G _).mp (List.find?_some h)⟩

abbrev xorGroup : Group (Fin 4) :=
  ((finProdFinEquiv (m := 2) (n := 2)).symm.trans Multiplicative.ofAdd).group

abbrev cycleGroup : Group (Fin 4) :=
  (Multiplicative.ofAdd (α := Fin 4)).group

theorem xor_trial :
    letI := xorGroup
    discover (Fin 4) = some 1 ∧ checkLaw (Fin 4) 3 = true := by decide

theorem edited :
    letI := cycleGroup
    discover (Fin 4) = some 3 ∧ checkLaw (Fin 4) 1 = false := by decide

/-- Square a product by sharing the product under a binder. -/
def argument : Term Symbol [.base,.base] .base :=
  .letE (monoidOps.times (.var (.there .here)) (.var .here))
    (monoidOps.times (.var .here) (.var .here))

abbrev Three := Equiv.Perm (Fin 3)

theorem inverse_square (a b : Three) (s : List Ty) (z : Stack Three s) :
    run ops (compileCode (monoidOps.shared argument 5) s) ((((),a),b),z) =
      ((b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹),z) := by
  have h := order_law Three
  rw [Fintype.card_perm, Fintype.card_fin] at h
  rw [replay Three (k := 5) h]
  change (((a*b)*(a*b))⁻¹,z) = _
  rw [mul_inv_rev, mul_inv_rev]

theorem distinguish :
    let a : Three := Equiv.swap 0 1
    let b : Three := Equiv.swap 1 2
    (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹) ≠ (a⁻¹ * b⁻¹) * (a⁻¹ * b⁻¹) := by
  intro a b h
  have e := congrArg (fun p : Three => p 0) h
  exact (by decide : (1 : Fin 3) ≠ 2) e

def sizes := [0,1,3,5,23].map fun k =>
  ((Assembly.estimate (monoidOps.plug argument k)).size,
   (Assembly.estimate (monoidOps.shared argument k)).size)

theorem size_check : sizes = [(2,2),(38,28),(110,63),(182,80),(830,134)] := by
  simp only [sizes, List.map, PowerProgram.shared, PowerProgram.binary,
    Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]
  decide
end InverseSpecialization
