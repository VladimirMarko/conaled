import SquareKit.ExceptionalHomFamiliesTransport
import Examples.ExceptionalInternalHom

/-! Whole-function observations of the nonidentity family transport. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory ExceptionalHomFamilies
namespace Examples.ExceptionalHomTransport
open Examples.ExceptionalInternalHom

/-- The swapped function retains all three unequal observations. -/
theorem swapped_function :
    (iso (swap.obj Coefficient)).hom.app Nat (swapSum.app Coefficient ≫ observe) =
      fun b => (iso Coefficient).hom.app Nat observe (!b) :=
  swap_hom_apply Coefficient Nat observe

example : (((iso (swap.obj Coefficient)).hom.app Nat
    (swapSum.app Coefficient ≫ observe)) false).hom false = (23 : Nat) := by
  rw [swapped_function]
  exact hom_apply Coefficient Nat observe true false

example : (((iso (swap.obj Coefficient)).hom.app Nat
    (swapSum.app Coefficient ≫ observe)) false).hom true = (31 : Nat) := by
  rw [swapped_function]
  exact hom_apply Coefficient Nat observe true true

example : (((iso (swap.obj Coefficient)).hom.app Nat
    (swapSum.app Coefficient ≫ observe)) true).hom () = (17 : Nat) := by
  rw [swapped_function]
  exact hom_apply Coefficient Nat observe false ()

/-- Transport applies independently of a target postcomposition. -/
theorem target_change (A : Bool → Type) (B B' : Type)
    (h : Sigma A ⟶ B) (k : B ⟶ B') :
    (iso (swap.obj A)).hom.app B' (swapSum.app A ≫ (h ≫ k)) =
      fun b => (iso A).hom.app B' (h ≫ k) (!b) :=
  swap_hom_apply A B' (h ≫ k)

/-- An independently chosen coefficient map retains its full dependent values. -/
theorem coefficient_change (A A' : Bool → Type) (B : Type)
    (a : A' ⟶ A) (h : Sigma A ⟶ B) :
    (iso (swap.obj A')).hom.app B (swapSum.app A' ≫ (sum.map a ≫ h)) =
      fun b => (iso A').hom.app B (sum.map a ≫ h) (!b) :=
  swap_hom_apply A' B (sum.map a ≫ h)
end Examples.ExceptionalHomTransport
