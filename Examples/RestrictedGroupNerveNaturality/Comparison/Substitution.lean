import Examples.RestrictedGroupNerveNaturality.Comparison.RebuiltRecords
import Examples.RestrictedGroupNerveNaturality.Comparison.RebuiltPaths
import Examples.RestrictedGroupNerveNaturality.Original.Complete
import Examples.RestrictedGroupNerveNaturality.Cartesian.Forward

/-! Naturality of the selected cross-model structure-path comparison. -/

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.SelectedPsiSubstitution
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def mappedSource
    (H : Presheaf.Term (Presheaf.homogeneousPath _
      (RebuiltPointSubstitution.sourcePath G σ (Pointed.sourceStructuredPath G Γ e E g))
      (Pointed.sourceStructuredPath G Δ e (RebuiltRepresentation.sourceWitness G σ e E) g))) :=
  Cartesian.homogeneousPathMap (StructuredPathComparison.comparison G Δ) (Cartesian.homogeneousTerm H)
noncomputable def mappedComparison := RebuiltPointSubstitution.targetHigher G σ
  (StructuredPathComparison.selectedForwardNamed G Γ e E g)
noncomputable def comparison
    (Hs : Presheaf.Term (Presheaf.homogeneousPath _
      (RebuiltPointSubstitution.sourcePath G σ (Pointed.sourceStructuredPath G Γ e E g))
      (Pointed.sourceStructuredPath G Δ e (RebuiltRepresentation.sourceWitness G σ e E) g)))
    (Ht : Cartesian.Term (Cartesian.homogeneousPath _
      (RebuiltPointSubstitution.targetPath G σ (Pointed.targetStructuredPath G Γ e (alignedWitness G Γ e E) g))
      (Pointed.targetStructuredPath G Δ e (RebuiltRepresentation.targetWitness G σ e (alignedWitness G Γ e E)) g))) :=
  GenericStructuredCells.vertical .carrier (targetCode G Δ) (targetCode G Δ)
    (Pointed.targetPoint G Δ) (Pointed.targetPoint G Δ)
    (mappedSource G σ e E g Hs)
    (GenericStructuredCells.vertical .carrier (targetCode G Δ) (targetCode G Δ)
      (Pointed.targetPoint G Δ) (Pointed.targetPoint G Δ)
      (StructuredPathComparison.selectedForwardNamed G Δ e (RebuiltRepresentation.sourceWitness G σ e E) g)
      (GenericStructuredCells.vertical .carrier (targetCode G Δ) (targetCode G Δ)
        (Pointed.targetPoint G Δ) (Pointed.targetPoint G Δ)
        (RebuiltRecordBridge.forwardComparison G σ e E g)
        (GenericStructuredCells.vertical .carrier (targetCode G Δ) (targetCode G Δ)
          (Pointed.targetPoint G Δ) (Pointed.targetPoint G Δ)
          (GenericStructuredCells.reverse .carrier (targetCode G Δ) (targetCode G Δ)
            (Pointed.targetPoint G Δ) (Pointed.targetPoint G Δ) Ht)
          (GenericStructuredCells.reverse .carrier (targetCode G Δ) (targetCode G Δ)
            (Pointed.targetPoint G Δ) (Pointed.targetPoint G Δ) (mappedComparison G σ e E g)))))
end Examples.RestrictedGroupNerveComparison.SelectedPsiSubstitution
end

section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.SelectedPsiSubstitution
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def comparisonComplete := comparison G σ e E g
  (RecoveryCodeChange.sourceForwardComplete G σ e E g)
  (CartesianRecoveryCodeChange.targetForward G σ e (alignedWitness G Γ e E) g)
end Examples.RestrictedGroupNerveComparison.SelectedPsiSubstitution
end
