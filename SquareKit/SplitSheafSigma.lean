import SquareKit.SplitSheaf
import SquareKit.SplitFunctionDiagram
/-! Dependent sums of split sheaf families. Reassociation of total spaces
constructs the sheaf certificate; substitution is definitional. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory ElementFamilies
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ Δ : Sheaf J (Type w)}
def sigmaFamily (A : Ty Γ) (B : Ty (extension A)) : Γ.obj.Elements ⥤ Type w :=
  ElementFamilies.total A.family (SplitFunctionDiagram.totalDiagram A.family (𝟭 _) ⋙ B.family)
def sigmaTotalIso (A : Ty Γ) (B : Ty (extension A)) :
    SplitPresheaf.extension (sigmaFamily A B) ≅ (extension B).obj where
  hom := {app U := ↾fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩}
  inv := {app U := ↾fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩}
def sigma (A : Ty Γ) (B : Ty (extension A)) : Ty Γ where
  family := sigmaFamily A B
  isSheaf := (Presheaf.isSheaf_of_iso_iff (J := J) (sigmaTotalIso A B)).2 (extension B).property
theorem sigma_sub (A : Ty Γ) (B : Ty (extension A)) (σ : Δ ⟶ Γ) :
    tySub (sigma A B) σ = sigma (tySub A σ) (tySub B (lift A σ)) := rfl
def sigmaIso (A : Ty Γ) (B : Ty (extension A)) : extension (sigma A B) ≅ extension B where
  hom := ⟨(sigmaTotalIso A B).hom⟩
  inv := ⟨(sigmaTotalIso A B).inv⟩
end SquareKit.SplitSheaf
