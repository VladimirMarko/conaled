import Examples.RestrictedGroupNerveSubstitution
import Examples.RestrictedGroupNerveNaturality.Original.CodeChange
import Examples.RestrictedGroupNerveNaturality.Original.HigherPaths
import Examples.RestrictedGroupNerveNaturality.Original.SuppliedPaths

section StructuredCodeChange
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.RecoveryCodeChange
open CategoryTheory SquareKit.Cubical.Presheaf
universe u
variable {Ξ : Context.{u+1}} {a b : Ξ ⟶ smallFamilyCodes.{u}}
theorem structured_path_heq (h : a = b)
    (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
    (hs : HEq s t)
    (f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode a)
    (g : SmallUniverse.liftedDecode b ⟶ SmallUniverse.liftedDecode b) (hf : HEq f g)
    (E : HomotopyEquivalence f) (F : HomotopyEquivalence g) (hE : HEq E F)
    (P : Term (homogeneousPath (SmallUniverse.liftedDecode a) (Term.map f s) s))
    (Q : Term (homogeneousPath (SmallUniverse.liftedDecode b) (Term.map g t) t))
    (hP : HEq P Q) :
    HEq (Pointed.GenericField.structuredPath a a s s f E P)
      (Pointed.GenericField.structuredPath b b t t g F Q) := by
  cases h
  cases eq_of_heq hs
  cases eq_of_heq hf
  cases eq_of_heq hE
  cases eq_of_heq hP
  rfl
theorem structured_body_eq (h : a = b)
    (s : Term (SmallUniverse.liftedDecode a)) (t : Term (SmallUniverse.liftedDecode b))
    (hs : HEq s t)
    (f : SmallUniverse.liftedDecode a ⟶ SmallUniverse.liftedDecode a)
    (g : SmallUniverse.liftedDecode b ⟶ SmallUniverse.liftedDecode b) (hf : HEq f g)
    (E : HomotopyEquivalence f) (F : HomotopyEquivalence g) (hE : HEq E F)
    (P : Term (homogeneousPath (SmallUniverse.liftedDecode a) (Term.map f s) s))
    (Q : Term (homogeneousPath (SmallUniverse.liftedDecode b) (Term.map g t) t))
    (hP : HEq P Q) :
    pathApp (Pointed.GenericField.structuredPath a a s s f E P) =
      pathApp (Pointed.GenericField.structuredPath b b t t g F Q) := by
  cases h
  cases eq_of_heq hs
  cases eq_of_heq hf
  cases eq_of_heq hE
  cases eq_of_heq hP
  rfl
end Examples.RestrictedGroupNerveComparison.RecoveryCodeChange

end StructuredCodeChange

section RebuiltSourceWitness
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.RecoveryCodeChange
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
theorem source_witness_heq (e : G ≃* G)
    (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) :
    HEq (RebuiltRepresentation.sourceWitness G σ e E) (E.reindex (Presheaf.raisedSub σ)) :=
  Presheaf.RecoveryCodeChange.conjugate_cast_heq _ _
    (RebuiltRepresentation.sourceDecoder_eq G σ) _ _
    (RebuiltRepresentation.sourceConjugate G σ e) (E.reindex (Presheaf.raisedSub σ))
end Examples.RestrictedGroupNerveComparison.RecoveryCodeChange

end RebuiltSourceWitness

section RebuiltSourceObservations
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.RecoveryCodeChange
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
theorem source_point_heq :
    HEq (Pointed.sourcePoint G Δ)
      ((Pointed.sourcePoint G Γ).reindex (Presheaf.raisedSub σ)) :=
  Presheaf.RecoveryCodeChange.point_eqToIso_heq _ _ rfl _ _
    (RebuiltPointSubstitution.sourcePoint G σ)
theorem source_map_heq (e : G ≃* G) :
    HEq (sourceAut G Δ e).hom
      (Functor.whiskerLeft (Presheaf.raisedSub σ).mapElements (sourceAut G Γ e).hom) :=
  Presheaf.RecoveryCodeChange.conjugate_map_eqToIso_heq _ _
    (RebuiltRepresentation.sourceDecoder_eq G σ) _ _
    (RebuiltRepresentation.sourceConjugate G σ e)
theorem source_preservation_heq (e : G ≃* G) (g : G) :
    HEq (Pointed.sourcePreservationTerm G Δ e g)
      (Presheaf.homogeneousReindex (Pointed.sourcePreservationTerm G Γ e g) (Presheaf.raisedSub σ)) :=
  Presheaf.RecoveryCodeChange.path_map_eqToIso_heq _ _
    (RebuiltRepresentation.sourceDecoder_eq G σ) _ _
    (RebuiltRepresentation.sourcePreservation G σ e g)
end Examples.RestrictedGroupNerveComparison.RecoveryCodeChange

end RebuiltSourceObservations

section RebuiltSourceStructured
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.RecoveryCodeChange
open CategoryTheory SquareKit.Cubical
variable (G : Type) [Group G] {Γ Δ : Presheaf.Context.{0}} (σ : Δ ⟶ Γ)
theorem source_structured_body (e : G ≃* G)
    (E : Presheaf.HomotopyEquivalence (sourceAut G Γ e).hom) (g : G) :
    Presheaf.pathApp (Pointed.sourceStructuredPath G Δ e
      (RebuiltRepresentation.sourceWitness G σ e E) g) =
    Presheaf.pathApp (Pointed.GenericField.structuredPath
      (Presheaf.raisedSub σ ≫ sourceCode G Γ) (Presheaf.raisedSub σ ≫ sourceCode G Γ)
      ((Pointed.sourcePoint G Γ).reindex (Presheaf.raisedSub σ))
      ((Pointed.sourcePoint G Γ).reindex (Presheaf.raisedSub σ))
      (Functor.whiskerLeft (Presheaf.raisedSub σ).mapElements (sourceAut G Γ e).hom)
      (E.reindex (Presheaf.raisedSub σ))
      (Presheaf.homogeneousReindex (Pointed.sourcePreservationTerm G Γ e g) (Presheaf.raisedSub σ))) :=
  structured_body_eq (Presheaf.GroupNerve.code_reindex G σ) _ _ (source_point_heq G σ)
    _ _ (source_map_heq G σ e) _ _ (source_witness_heq G σ e E)
    _ _ (source_preservation_heq G σ e g)
end Examples.RestrictedGroupNerveComparison.RecoveryCodeChange

end RebuiltSourceStructured

section RebuiltForwardLeft
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace Examples.RestrictedGroupNerveComparison.RecoveryCodeChange
open CategoryTheory SquareKit.Cubical.Presheaf
variable (G : Type) [Group G] {Γ Δ : Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
theorem source_reindex_body :
    pathApp (RebuiltPointSubstitution.sourcePath G σ (Pointed.sourceStructuredPath G Γ e E g)) =
    pathApp (PointedCarrierSubstitution.reindexPath
      (sourceCode G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ) (raisedSub σ)
      (Pointed.sourceStructuredPath G Γ e E g)) := by
  let q := homogeneousPathMap
    (StructureIdentity.Native.objectsReindexIso .carrier (raisedSub σ)).hom
    (homogeneousReindex (Pointed.sourceStructuredPath G Γ e E g) (raisedSub σ))
  have h₀ := RecoveryWholeValues.endpoint_pathApp
    (RebuiltPointSubstitution.sourceObject G σ) (RebuiltPointSubstitution.sourceObject G σ) q
  have h₁ := RecoveryWholeValues.endpoint_pathApp
    (StructureIdentity.Native.objectOf_reindex .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ) (raisedSub σ))
    (StructureIdentity.Native.objectOf_reindex .carrier (sourceCode G Γ) (Pointed.sourcePoint G Γ) (raisedSub σ)) q
  exact h₀.trans h₁.symm
end Examples.RestrictedGroupNerveComparison.RecoveryCodeChange

end RebuiltForwardLeft

section RebuiltForwardConsumer
set_option autoImplicit false
set_option warningAsError true
namespace Examples.RestrictedGroupNerveComparison.RecoveryCodeChange
open CategoryTheory SquareKit.Cubical.Presheaf
variable (G : Type) [Group G] {Γ Δ : Context.{0}} (σ : Δ ⟶ Γ)
  (e : G ≃* G) (E : HomotopyEquivalence (sourceAut G Γ e).hom) (g : G)
noncomputable def sourceForwardFromGeneric := fun H => RecoveryHigherBodies.comparison
  (RebuiltPointSubstitution.sourcePath G σ (Pointed.sourceStructuredPath G Γ e E g))
  (Pointed.sourceStructuredPath G Δ e (RebuiltRepresentation.sourceWitness G σ e E) g)
  (PointedCarrierSubstitution.reindexPath
    (sourceCode G Γ) (sourceCode G Γ) (Pointed.sourcePoint G Γ) (Pointed.sourcePoint G Γ) (raisedSub σ)
    (Pointed.sourceStructuredPath G Γ e E g))
  (Pointed.GenericField.structuredPath (raisedSub σ ≫ sourceCode G Γ) (raisedSub σ ≫ sourceCode G Γ)
    ((Pointed.sourcePoint G Γ).reindex (raisedSub σ)) ((Pointed.sourcePoint G Γ).reindex (raisedSub σ))
    (Functor.whiskerLeft (raisedSub σ).mapElements (sourceAut G Γ e).hom) (E.reindex (raisedSub σ))
    (homogeneousReindex (Pointed.sourcePreservationTerm G Γ e g) (raisedSub σ)))
  H (source_reindex_body G σ e E g) (source_structured_body G σ e E g)
end Examples.RestrictedGroupNerveComparison.RecoveryCodeChange

end RebuiltForwardConsumer
