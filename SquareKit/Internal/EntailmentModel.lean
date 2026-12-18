import SquareKit.Internal.SubterminalChange

/-! Models of a single entailment. An object is a pair of monos to the
terminal object and a map between them over the terminal. Morphisms are
commuting squares and can be noninvertible. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.Internal.Entailment
open CategoryTheory Limits
universe u v
abbrev Model (F : Type u) [Category.{v} F] [HasTerminal F] := Arrow (MonoOver (⊤_ F))

variable (F : Type u) [Category.{v} F] [HasTerminal F]

instance {P Q : Model F} : Subsingleton (P ⟶ Q) :=
  ⟨fun f g => Arrow.hom_ext f g (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

abbrev premise : Model F ⥤ MonoOver (⊤_ F) := Arrow.leftFunc
abbrev conclusion : Model F ⥤ MonoOver (⊤_ F) := Arrow.rightFunc

def diagonal : MonoOver (⊤_ F) ⥤ Model F := ArrowGeometry.diagonal _

def truth : MonoOver (⊤_ F) := MonoOver.mk (𝟙 _)

def withTruth : MonoOver (⊤_ F) ⥤ Model F where
  obj P := Arrow.mk (show P ⟶ truth F from MonoOver.homMk P.arrow (terminal.hom_ext _ _))
  map f := Arrow.homMk f (𝟙 _) (Subsingleton.elim _ _)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem diagonal_premise : diagonal F ⋙ premise F = 𝟭 _ := rfl
theorem diagonal_conclusion : diagonal F ⋙ conclusion F = 𝟭 _ := rfl
theorem withTruth_premise : withTruth F ⋙ premise F = 𝟭 _ := rfl
theorem withTruth_conclusion :
    withTruth F ⋙ conclusion F = (Functor.const _).obj (truth F) := rfl

end SquareKit.Internal.Entailment
