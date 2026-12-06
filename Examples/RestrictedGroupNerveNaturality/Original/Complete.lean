import Examples.RestrictedGroupNerveNaturality.Original.ForwardMaps
import Examples.RestrictedGroupNerveNaturality.Original.PreservationInputNaturality
import Examples.RestrictedGroupNerveNaturality.Original.RebuiltWitness
import Examples.RestrictedGroupNerveNaturality.Original.SeedAssembly
import Examples.RestrictedGroupNerveNaturality.Original.WitnessRecovery

section OriginalForwardComplete
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def genericNaturalityComplete := genericNaturality a σ f E s t P
  (RecoverySeedAssembled.mappedSeedComplete a s σ)
  (RecoveryCanonicalInput.preservation_input a f E s t σ P)
  (reordered_witness a s t f E P)
  (reordered_witness (σ ≫ a) (s.reindex σ) (t.reindex σ)
    (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (homogeneousReindex P σ))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
namespace Examples.RestrictedGroupNerveComparison.RecoveryCodeChange
open CategoryTheory SquareKit.Cubical.Presheaf
variable (G : Type) [Group G] {Γ Δ : Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def sourceForwardComplete := sourceForwardFromGeneric G σ e E g
  (RecoverySuppliedWhole.genericNaturalityComplete (sourceCode G Γ) (raisedSub σ) (sourceAut G Γ e).hom E
    (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ) (Pointed.sourcePreservationTerm G Γ e g))
noncomputable example : Term (homogeneousPath
    (homogeneousPath (StructureIdentity.Native.objects .carrier (raisedContext Δ))
      (StructureIdentity.Native.objectOf .carrier (sourceCode G Δ) (Pointed.sourcePoint G Δ))
      (StructureIdentity.Native.objectOf .carrier (sourceCode G Δ) (Pointed.sourcePoint G Δ)))
    (RebuiltPointSubstitution.sourcePath G σ (Pointed.sourceStructuredPath G Γ e E g))
    (Pointed.sourceStructuredPath G Δ e (RebuiltRepresentation.sourceWitness G σ e E) g)) :=
  sourceForwardComplete G σ e E g
end Examples.RestrictedGroupNerveComparison.RecoveryCodeChange

end OriginalForwardComplete
