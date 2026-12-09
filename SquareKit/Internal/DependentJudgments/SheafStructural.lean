import SquareKit.SplitSheafProposition
import SquareKit.SplitSheafConstant
import SquareKit.Internal.DependentJudgments.Comprehension

/-! Sheaf comprehension interprets the guarded structural source judgments. -/
noncomputable section
namespace SquareKit.SplitSheaf
open CategoryTheory Opposite
universe u v w
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {Γ : Sheaf J (Type w)}

def constantRead {B : Sheaf J (Type w)} (t : Tm (constant B Γ)) : Γ ⟶ B :=
  pair (constant B Γ) (𝟙 Γ) t ≫ constantValue B

def structuralModel (Base : Sheaf J (Type w)) (Fiber : Ty Base) :
    Internal.PathTransport.Typed.StructuralModel.{max u v (w + 1)} where
  Context := Sheaf J (Type w)
  Family Γ := Ty Γ
  Section _ A := ULift.{max u v (w + 1)} (Tm A)
  Substitution Δ Γ := ULift.{max u v (w + 1)} (Δ ⟶ Γ)
  empty := Sheaf.terminal J Limits.Types.isTerminalPUnit
  extend _ A := extension A
  idSub _ := ⟨𝟙 _⟩
  compSub σ τ := ⟨τ.down ≫ σ.down⟩
  subTy A σ := tySub A σ.down
  subTm t σ := ⟨tmSub t.down σ.down⟩
  weaken _ A := ⟨p A⟩
  genericVariable _ A := ⟨q A⟩
  pairSub A σ t := ⟨pair A σ.down t.down⟩
  base Γ := constant Base Γ
  fiber x := tySub Fiber (constantRead x.down)
  identity A x y := identityType A x.down y.down
  reflexivity A x := ⟨reflexivity A x.down⟩
  comp_id_left _ := ULift.ext (Category.comp_id _)
  comp_id_right _ := ULift.ext (Category.id_comp _)
  comp_assoc _ _ _ := ULift.ext (Category.assoc _ _ _).symm
  subTy_id _ := rfl
  subTy_comp _ _ _ := rfl
  subTm_id _ := HEq.rfl
  subTm_comp _ _ _ := HEq.rfl
  base_sub _ := rfl
  fiber_sub _ _ := rfl
  identity_sub _ _ _ _ := rfl
  refl_sub _ _ _ := HEq.rfl
  weaken_pair _ _ _ := rfl
  variable_pair _ _ _ := HEq.rfl
  pair_eta _ _ := rfl

end SquareKit.SplitSheaf
