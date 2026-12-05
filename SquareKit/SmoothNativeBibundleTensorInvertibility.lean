import SquareKit.SmoothNativeBibundleTensorNaturality
import SquareKit.SheafGroupoidBibundlePrincipality

/-! Native two-sided tensor inverses and the exact smooth left-principality criterion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeBibundle.Tensor
open CategoryTheory ManifoldRealization SmoothNativeGroupoid
open scoped Manifold ContDiff
open scoped CategoryTheory.Pseudofunctor.StrongTrans
variable {m n : ℕ} {B C O A E : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace E] [ChartedSpace (Space m) E] [IsManifold (modelWithCorners m) ∞ E]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (H : Operations O A) [H.Laws] (SH : H.Geometry (n := n))
  (P : Bibundle (E := E) G SG H SH)

/-- A two-sided inverse with an actual smooth total carrier and native evaluation maps.
The inverse laws for these maps follow from right principality. -/
structure TensorInverse where
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  [charted : ChartedSpace (Space n) Carrier]
  [manifold : IsManifold (modelWithCorners n) ∞ Carrier]
  inverse : Bibundle (E := Carrier) H SH G SG
  evaluation : Map (bibundle G SG H SH G SG P inverse) (identity G SG)
  coevaluation : Map (bibundle H SH G SG H SH inverse P) (identity H SH)

attribute [instance] TensorInverse.topology TensorInverse.charted TensorInverse.manifold

/-- The structured comparisons send actual native inverse data to actual sheaf tensor inverse data. -/
def TensorInverse.realized (i : TensorInverse G SG H SH P) :
    SheafGroupoid.Bibundle.TensorInverse (Realization.toBibundle G SG P) where
  inverse := Realization.toBibundle H SH i.inverse
  evaluation := (comparison G SG H SH G SG P i.inverse).symm ≪≫
    asIso (Map.Realization.toSheafMap G SG i.evaluation) ≪≫ identityComparison G SG
  coevaluation := (comparison H SH G SG H SH i.inverse P).symm ≪≫
    asIso (Map.Realization.toSheafMap H SH i.coevaluation) ≪≫ identityComparison H SH

theorem TensorInverse.leftPrincipal (i : TensorInverse G SG H SH P) : P.LeftPrincipal :=
  (Principality.leftPrincipal_iff G SG P).mpr ((i.realized G SG H SH P).leftPrincipal _)

@[simp] theorem TensorInverse.evaluation_inverse (i : TensorInverse G SG H SH P) :
    i.evaluation.comp i.evaluation.inverse = Map.ident (bibundle G SG H SH G SG P i.inverse) :=
  Map.comp_inverse _
@[simp] theorem TensorInverse.inverse_evaluation (i : TensorInverse G SG H SH P) :
    i.evaluation.inverse.comp i.evaluation = Map.ident (identity G SG) := Map.inverse_comp _
@[simp] theorem TensorInverse.coevaluation_inverse (i : TensorInverse G SG H SH P) :
    i.coevaluation.comp i.coevaluation.inverse = Map.ident (bibundle H SH G SG H SH i.inverse P) :=
  Map.comp_inverse _
@[simp] theorem TensorInverse.inverse_coevaluation (i : TensorInverse G SG H SH P) :
    i.coevaluation.inverse.comp i.coevaluation = Map.ident (identity H SH) := Map.inverse_comp _

variable (hp : P.LeftPrincipal)
abbrev oppositeSheaf := SheafGroupoid.Bibundle.opposite (Realization.toBibundle G SG P)
  (Principality.realized_leftPrincipal G SG P hp)
abbrev OppositeTotal := Recovery.Total H SH (oppositeSheaf G SG H SH P hp)
abbrev opposite := Recovery.bibundle H SH (oppositeSheaf G SG H SH P hp)
def oppositeComparison : Realization.toBibundle H SH (opposite G SG H SH P hp) ≅
    oppositeSheaf G SG H SH P hp := Recovery.counitIso H SH _

def oppositeEvaluation : Map (bibundle G SG H SH G SG P (opposite G SG H SH P hp)) (identity G SG) :=
  Map.Realization.fromSheafMap G SG
    ((comparison G SG H SH G SG P (opposite G SG H SH P hp)).hom ≫
      (SheafGroupoid.Bibundle.tensorIso (Iso.refl (Realization.toBibundle G SG P))
        (oppositeComparison G SG H SH P hp)).hom ≫
      (SheafGroupoid.Bibundle.evaluationIso (Realization.toBibundle G SG P)
        (Principality.realized_leftPrincipal G SG P hp)).hom ≫ (identityComparison G SG).inv)

def oppositeCoevaluation : Map (bibundle H SH G SG H SH (opposite G SG H SH P hp) P) (identity H SH) :=
  Map.Realization.fromSheafMap H SH
    ((comparison H SH G SG H SH (opposite G SG H SH P hp) P).hom ≫
      (SheafGroupoid.Bibundle.tensorIso (oppositeComparison G SG H SH P hp)
        (Iso.refl (Realization.toBibundle G SG P))).hom ≫
      (SheafGroupoid.Bibundle.oppositeEvaluationIso (Realization.toBibundle G SG P)
        (Principality.realized_leftPrincipal G SG P hp)).hom ≫ (identityComparison H SH).inv)

/-- Primitive native left principality constructs the inverse rather than supplying it. -/
def TensorInverse.ofLeftPrincipal : TensorInverse G SG H SH P where
  Carrier := OppositeTotal G SG H SH P hp
  inverse := opposite G SG H SH P hp
  evaluation := oppositeEvaluation G SG H SH P hp
  coevaluation := oppositeCoevaluation G SG H SH P hp

theorem leftPrincipal_iff_tensorInverse : P.LeftPrincipal ↔ Nonempty (TensorInverse G SG H SH P) :=
  ⟨fun h => ⟨TensorInverse.ofLeftPrincipal G SG H SH P h⟩,fun ⟨i⟩ => i.leftPrincipal G SG H SH P⟩

/-- The criterion uses the actual tensor transformation on the associated bundle stacks. -/
theorem leftPrincipal_iff_stackEquivalence : P.LeftPrincipal ↔
    ∃ e : CategoryTheory.Bicategory.Equivalence
      (SheafGroupoid.Bundle.pseudofunctor (SmoothNativeGroupoid.Realization.operations G SG))
      (SheafGroupoid.Bundle.pseudofunctor (SmoothNativeGroupoid.Realization.operations H SH)),
      e.hom = SheafGroupoid.Bibundle.tensorTransformation (Realization.toBibundle G SG P) :=
  (Principality.leftPrincipal_iff G SG P).trans
    (SheafGroupoid.Bibundle.leftPrincipal_iff_stackEquivalence (Realization.toBibundle G SG P))

end SquareKit.SmoothNativeBibundle.Tensor
