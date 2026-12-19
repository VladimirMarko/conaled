import SquareKit.Internal.Cubical.SmoothDiagonalTransport
import SquareKit.Internal.Cubical.SmoothTwoSteps

/-! Extend the motive in two steps before the datum. Use this exact
family in the transport producing the value and computation line. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace Recenter
universe u
variable {A X : Context.{u}} {r : X ⟶ A} {x : A ⟶ X}
    {U M T : Ordinary.{u}} {p : T ⟶ δ A}
    {d : M ⟶ U}
variable {K : Context.{u}}
variable (L : LocalOperations (toUnit U)) (Q : LocalOperations d)
    {H : Composition (delta r)} (hr : H.Lawful)

variable {π : A ⟶ K} (hx : x ≫ r = 𝟙 _) {F : Composition (delta π)} (hp : F.Lawful)

variable {B : Ordinary.{u}} {j : δ X ⟶ B} {l : B ⟶ T}
    (D : Presentation (delta r) (delta x) (j ≫ l) p)
    (I : Universal j (l ≫ p) (toUnit U)) (O : Universal l p (toUnit U))

abbrev Along (Z : Before D π hx U) (θ : pullback p (delta (forget π r U)) ⟶ U) :=
  TwoSteps (IsPullback.of_hasPullback p (delta (forget π r U))).flip
    Z.square I O (motive π r U) θ

include L hr hp in
theorem staged_binding :
    ∃ J : Binding D π hx Q, Nonempty (Along hx D I O J.before J.familyName) := by
  apply binding_with D L Q hr hx hp (fun Z θ => Nonempty (Along hx D I O Z θ))
  intro Z
  obtain ⟨θ, ⟨H⟩⟩ := exists_twoSteps (IsPullback.of_hasPullback p (delta (forget π r U))).flip
    Z.square I O (motive π r U)
  exact ⟨θ, H.both, ⟨H⟩⟩
end SquareKit.Cubical.SmoothModes.Crisp.Diagonal
