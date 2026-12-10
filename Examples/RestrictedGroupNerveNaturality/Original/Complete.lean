import SquareKit.Internal.Cubical.NativeStructureMapNaturality
import Examples.RestrictedGroupNerveNaturality.Original.RebuiltWitness

section OriginalForwardComplete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.RecoveryCodeChange
open CategoryTheory SquareKit.Cubical.Presheaf
variable (G : Type) [Group G] {Γ Δ : Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def sourceForwardComplete := sourceForwardFromGeneric G σ e E g
  (StructureMapNaturality.naturality (sourceCode G Γ) (sourceAut G Γ e).hom E
    (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ) (Pointed.sourcePreservationTerm G Γ e g) (raisedSub σ))
noncomputable example : Term (homogeneousPath
    (homogeneousPath (StructureIdentity.Native.objects .carrier (raisedContext Δ))
      (StructureIdentity.Native.objectOf .carrier (sourceCode G Δ) (Pointed.sourcePoint G Δ))
      (StructureIdentity.Native.objectOf .carrier (sourceCode G Δ) (Pointed.sourcePoint G Δ)))
    (RebuiltPointSubstitution.sourcePath G σ (Pointed.sourceStructuredPath G Γ e E g))
    (Pointed.sourceStructuredPath G Δ e (RebuiltRepresentation.sourceWitness G σ e E) g)) :=
  sourceForwardComplete G σ e E g
end Examples.RestrictedGroupNerveComparison.RecoveryCodeChange

end OriginalForwardComplete
