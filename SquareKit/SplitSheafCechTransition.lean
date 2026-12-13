import SquareKit.SplitSheafCech
import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-! Singleton descent on a split display, before imposing a cover condition. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.SplitSheaf.Cech
open CategoryTheory Pseudofunctor.LocallyDiscreteOpToCat
universe u v w s t
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {X : Sheaf J (Type w)} {A : Ty X}
variable {F : Pseudofunctor (LocallyDiscrete (Sheaf J (Type w))ᵒᵖ) Cat.{s, t}}
variable (D : F.DescentData (fun _ : Unit => p A))

/-- Restrict the universal transition to a parameterized pair of lifts. -/
abbrev pullTransition {Y : Sheaf J (Type w)} (k : Y ⟶ double A) :=
  pullHom (F := F) (D.hom (i₁ := ()) (i₂ := ()) (first A ≫ p A) (first A) (second A) rfl rfl)
    k (k ≫ first A) (k ≫ second A) rfl rfl

theorem pullTransition_eq {Y : Sheaf J (Type w)} (k : Y ⟶ double A) :
    pullTransition D k =
      D.hom (i₁ := ()) (i₂ := ()) (k ≫ first A ≫ p A) (k ≫ first A) (k ≫ second A) rfl rfl :=
  D.pullHom_hom (i₁ := ()) (i₂ := ()) k (first A ≫ p A) _ rfl (first A) (second A) rfl rfl _ _ rfl rfl

theorem pullTransition_diagonal : pullTransition D (diagonal A) = 𝟙 _ := by
  rw [pullTransition_eq]
  exact D.hom_self (i := ()) (p A) (𝟙 _) rfl

theorem pullTransition_comp :
    pullTransition D (firstSecond A) ≫ pullTransition D (secondThird A) =
      pullTransition D (firstThird A) := by
  rw [pullTransition_eq, pullTransition_eq, pullTransition_eq]
  exact D.hom_comp (i₁ := ()) (i₂ := ()) (i₃ := ())
    (firstSecond A ≫ first A ≫ p A) (firstSecond A ≫ first A)
    (firstSecond A ≫ second A) (firstThird A ≫ second A) rfl rfl rfl

end SquareKit.SplitSheaf.Cech
