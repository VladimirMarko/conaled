import SquareKit.ExceptionalHomFamilies
import SquareKit.ExceptionalHomTransport

/-! Boolean reindexing preserves the selected exceptional projection formula and
therefore transports the complete internal-Hom function. -/
set_option autoImplicit false
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.TwoSquare
namespace CategoryTheory.ExceptionalHomFamilies
open ExceptionalInternalHom
universe u

/-- Nonidentity reindexing of dependent set families. -/
def swap : (Bool → Type u) ⥤ (Bool → Type u) where
  obj A b := A (!b)
  map h b := h (!b)

/-- Constant families commute with reindexing. -/
def swapPull : TwoSquare (𝟭 (Type u)) pull pull swap where
  app _ _ := 𝟙 _

/-- A dependent pair transports its actual Boolean index. -/
def swapSum : TwoSquare swap sum sum (𝟭 (Type u)) where
  app A := ↾fun x => ⟨!x.1, x.2⟩

/-- Pointwise tensor is preserved by reindexing. -/
def swapTensor : TensorComparison swap where
  square _ := { app := fun _ _ => 𝟙 _ }
  naturality _ _ := rfl

/-- The unchanged target has its native tensor comparison. -/
def targetTensor : TensorComparison (𝟭 (Type u)) where
  square _ := { app := fun _ => 𝟙 _ }
  naturality _ _ := rfl

/-- The selected, index-preserving PF commutes with the swap. -/
theorem swap_compatible : Transport.Compatible targetTensor swapTensor swapPull swapSum
    projectionFormula projectionFormula := by
  intro A T
  rfl

/-- The general transport theorem on every function, before evaluating any element. -/
theorem swap_transport (A : Bool → Type u) (B : Type u) :
    (iso A).hom.app B ≫
      Transport.rightEndpoint ordinary exceptional ordinary exceptional swapTensor swapPull swapSum A B =
    Transport.leftEndpoint targetTensor swapSum A B ≫ (iso (swap.obj A)).hom.app B :=
  Transport.hom_transport ordinary exceptional ordinary exceptional targetTensor swapTensor
    swapPull swapSum projectionFormula projectionFormula swap_compatible A B

/-- Explicit computation of the left endpoint on the entire function. -/
theorem swap_left_apply (A : Bool → Type u) (B : Type u) (h : Sigma A ⟶ B) :
    Transport.leftEndpoint targetTensor swapSum A B h = swapSum.app A ≫ h := by
  rfl

/-- Explicit computation of the right endpoint reindexes the full dependent function. -/
theorem swap_right_apply (A : Bool → Type u) (B : Type u) (h : ∀ b, A b ⟶ B) :
    Transport.rightEndpoint ordinary exceptional ordinary exceptional swapTensor swapPull swapSum A B h =
      fun b => h (!b) := by
  rfl

/-- The swapped H observation follows from generic transport, with both endpoints computed. -/
theorem swap_hom_apply (A : Bool → Type u) (B : Type u) (h : Sigma A ⟶ B) :
    (iso (swap.obj A)).hom.app B (swapSum.app A ≫ h) =
      fun b => (iso A).hom.app B h (!b) := by
  have e := congrArg (fun f => f h) (swap_transport A B)
  change Transport.rightEndpoint ordinary exceptional ordinary exceptional swapTensor swapPull swapSum A B
    ((iso A).hom.app B h) =
    (iso (swap.obj A)).hom.app B (Transport.leftEndpoint targetTensor swapSum A B h) at e
  exact e.symm
/-- Pasted swap data preserve the same selected PF. -/
theorem swap_twice_compatible :
    Transport.Compatible (targetTensor.comp targetTensor) (swapTensor.comp swapTensor)
      (swapPull ≫ₕ swapPull) (swapSum ≫ₕ swapSum) projectionFormula projectionFormula :=
  Transport.compatible_comp targetTensor swapTensor swapPull swapSum projectionFormula
    projectionFormula targetTensor swapTensor swapPull swapSum projectionFormula
    swap_compatible swap_compatible

/-- Pasting the primitive squares gives the same right endpoint as two successive swaps. -/
theorem swap_twice_right (A : Bool → Type u) (B : Type u) :
    Transport.rightEndpoint ordinary exceptional ordinary exceptional (swapTensor.comp swapTensor)
      (swapPull ≫ₕ swapPull) (swapSum ≫ₕ swapSum) A B =
    Transport.rightEndpoint ordinary exceptional ordinary exceptional swapTensor swapPull swapSum A B ≫
      Transport.rightEndpoint ordinary exceptional ordinary exceptional swapTensor swapPull swapSum (swap.obj A) B :=
  Transport.rightEndpoint_comp ordinary exceptional ordinary exceptional swapTensor swapPull swapSum
    ordinary exceptional swapTensor swapPull swapSum A B

/-- Twice-swapped families recover the original dependent values by Boolean involution. -/
def swapTwiceRecovery (A : Bool → Type u) : (swap ⋙ swap).obj A ⟶ A :=
  fun b => by cases b <;> exact 𝟙 _

/-- The pasted comparison retains the complete original family function after recovery. -/
theorem swap_twice_right_recovery (A : Bool → Type u) (B : Type u)
    (h : ∀ b, A b ⟶ B) (b : Bool) (a : ((swap ⋙ swap).obj A) b) :
    (Transport.rightEndpoint ordinary exceptional ordinary exceptional (swapTensor.comp swapTensor)
      (swapPull ≫ₕ swapPull) (swapSum ≫ₕ swapSum) A B h b).hom a =
      (h b).hom (swapTwiceRecovery A b a) := by
  rw [swap_twice_right]
  cases b <;> rfl

/-- Identify the twice-reindexed function object with its original fibers. -/
def recoverTwiceFunctions (A : Bool → Type u) (B : Type u)
    (k : ∀ b, ((swap ⋙ swap).obj A) b ⟶ B) : ∀ b, A b ⟶ B :=
  fun b => by cases b with
    | false => exact k false
    | true => exact k true

/-- The full pasted right comparison agrees with the identity interpretation after recovery. -/
theorem swap_twice_agrees_identity (A : Bool → Type u) (B : Type u)
    (h : ∀ b, A b ⟶ B) :
    recoverTwiceFunctions A B
      (Transport.rightEndpoint ordinary exceptional ordinary exceptional (swapTensor.comp swapTensor)
        (swapPull ≫ₕ swapPull) (swapSum ≫ₕ swapSum) A B h) =
      Transport.rightEndpoint ordinary exceptional ordinary exceptional TensorComparison.identity
        (TwoSquare.hId pull) (TwoSquare.hId sum) A B h := by
  rw [swap_twice_right, Transport.rightEndpoint_identity]
  funext b
  cases b <;> rfl

/-- The composed H theorem uses the compatible pasted primitive data. -/
theorem swap_twice_transport (A : Bool → Type u) (B : Type u) :
    (iso A).hom.app B ≫ Transport.rightEndpoint ordinary exceptional ordinary exceptional
      (swapTensor.comp swapTensor) (swapPull ≫ₕ swapPull) (swapSum ≫ₕ swapSum) A B =
    Transport.leftEndpoint (targetTensor.comp targetTensor) (swapSum ≫ₕ swapSum) A B ≫
      (iso ((swap ⋙ swap).obj A)).hom.app B :=
  Transport.hom_transport ordinary exceptional ordinary exceptional
    (targetTensor.comp targetTensor) (swapTensor.comp swapTensor)
    (swapPull ≫ₕ swapPull) (swapSum ≫ₕ swapSum) projectionFormula projectionFormula
    swap_twice_compatible A B

/-- Twice-swapped H recovers every value of the original H function. -/
theorem swap_twice_hom_recovery (A : Bool → Type u) (B : Type u) (h : Sigma A ⟶ B)
    (b : Bool) (a : ((swap ⋙ swap).obj A) b) :
    ((iso ((swap ⋙ swap).obj A)).hom.app B
      (Transport.leftEndpoint (targetTensor.comp targetTensor) (swapSum ≫ₕ swapSum) A B h) b).hom a =
      ((iso A).hom.app B h b).hom (swapTwiceRecovery A b a) := by
  have e := congrArg (fun f => ((f h) b).hom a) (swap_twice_transport A B)
  exact e.symm.trans (swap_twice_right_recovery A B ((iso A).hom.app B h) b a)
end CategoryTheory.ExceptionalHomFamilies
