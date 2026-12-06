import Examples.RestrictedGroupNerveNaturality.Original.PreservationInputs
import Examples.RestrictedGroupNerveNaturality.Original.SourceInputCharts
import Examples.RestrictedGroupNerveNaturality.Original.SourceInputComparison

section CanonicalWitnessObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedChartCanonical
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole RecoverySuppliedChart
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
set_option linter.defProp false in
noncomputable def witnessHomObservation := chart_hom_body (R := reindex (preservationWitnesses .carrier a s) (dataIndex a f E t)) (C := liftedDecode a) (s' := Term.map f s) (t' := t)
  (rawAlong a s (dataIndex a f E t))
  (congrArg₂ (fun k q => Term.map k q) (map_at a f E t) (source_at a f E s t))
  (target_at a f E t) (witnessIso a f E s t) rfl
set_option linter.defProp false in
noncomputable def witnessInvObservation := chart_inv_body (R := reindex (preservationWitnesses .carrier a s) (dataIndex a f E t)) (C := liftedDecode a) (s' := Term.map f s) (t' := t)
  (rawAlong a s (dataIndex a f E t))
  (congrArg₂ (fun k q => Term.map k q) (map_at a f E t) (source_at a f E s t))
  (target_at a f E t) (witnessIso a f E s t) rfl
end SquareKit.Cubical.Presheaf.RecoverySuppliedChartCanonical

end CanonicalWitnessObservation

section CanonicalWitnessCast
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedChartCanonical
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole RecoverySuppliedChart
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
set_option linter.defProp false in
noncomputable def witnessRawThroughCast
    (ρ : Γ ⟶ total (targetData .carrier a)) (e : ρ = dataIndex a f E t)
    (c : reindex (preservationWitnesses .carrier a s) ρ ≅
      reindex (preservationWitnesses .carrier a s) (dataIndex a f E t))
    (hc : c = eqToIso (congrArg (reindex (preservationWitnesses .carrier a s)) e))
    (x : Γ.Elements) (p : (reindex (preservationWitnesses .carrier a s) ρ).obj x) :=
  (heq_of_eq (witnessHomObservation a f E s t x (c.hom.app x p))).trans
    (reindex_cast_actual
      (reindex (targetCarrier a) (projection (targetData .carrier a)))
      (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
        (carrierEquivalence a).1) (sourceStructure .carrier a s))
      (targetStructure .carrier a) ρ (dataIndex a f E t) e c hc x p)
end SquareKit.Cubical.Presheaf.RecoverySuppliedChartCanonical

end CanonicalWitnessCast

section CanonicalInputObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
variable (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def newWitnessObservation (x : Δ.Elements) :=
  RecoverySuppliedChartCanonical.witnessHomObservation (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ) x
    ((newIndexCast a f E s t σ).hom.app x ((preservationInput a σ f E s t P).val x))
set_option linter.defProp false in
noncomputable def newCastWitnessObservation (x : Δ.Elements) :=
  RecoverySuppliedChartCanonical.witnessRawThroughCast (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ)
    (oldIndex a f E t σ ≫ newFields a σ) (new_index a f E t σ)
    (newIndexCast a f E s t σ) rfl x ((preservationInput a σ f E s t P).val x)
set_option linter.defProp false in
noncomputable def newBodyObservation (x : Δ.Elements) :=
  (newCastWitnessObservation a f E s t σ P x).trans (heq_of_eq
    ((composeContextual a f E s t σ x ((oldWitness a f E s t P).val (σ.mapElements.obj x))).trans
      ((chartContextual a f E s t σ x ((oldWitness a f E s t P).val (σ.mapElements.obj x))).trans
        (oldComposeContextual a f E s t σ x ((oldWitness a f E s t P).val (σ.mapElements.obj x))).symm)))
set_option linter.defProp false in
noncomputable def wholeBodyObservation (x : Δ.Elements) :=
  (newBodyObservation a f E s t σ P x).trans (heq_of_eq (oldBodyObservation a f E s t σ P x))
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end CanonicalInputObservation

section PathBodyExt
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {C : Family Γ} {s t : Term C}
theorem term_path_eq (p q : Term (homogeneousPath C s t))
    (H : ∀ x, HEq ((p.val x).val) ((q.val x).val)) : p = q := by
  apply Term.ext
  intro x
  exact Subtype.ext (eq_of_heq (H x))
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end PathBodyExt

section CompositeBodyExt
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {R S C : Family Γ} {a b : Term C}
theorem composite_path_eq (f : R ⟶ S) (g : S ⟶ homogeneousPath C a b)
    (p : Term R) (q : Term (homogeneousPath C a b))
    (H : ∀ x, HEq ((g.app x (f.app x (p.val x))).val) ((q.val x).val)) :
    Term.map g (Term.map f p) = q :=
  term_path_eq _ _ H
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end CompositeBodyExt

section CompositeMapsExt
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {R S T C : Family Γ} {a b : Term C}
theorem composite_maps_path_eq (f : R ⟶ S) (g : S ⟶ homogeneousPath C a b)
    (k : T ⟶ homogeneousPath C a b) (p : Term R) (q : Term T)
    (H : ∀ x, HEq ((g.app x (f.app x (p.val x))).val) ((k.app x (q.val x)).val)) :
    Term.map g (Term.map f p) = Term.map k q :=
  term_path_eq _ _ H
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end CompositeMapsExt

section CompositeRawAdapter
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def compositeRawAdapter := composite_maps_path_eq
  (R := Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)))
  (@Iso.hom (Family Δ) _
    (Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)))
    (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
      (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ)))
    (newIndexCast a f E s t σ))
  (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)).hom
  (homogeneousReindexIso (liftedDecode a) (Term.map f s) t σ).hom
  (preservationInput a σ f E s t P) (P.reindex σ)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end CompositeRawAdapter

section InputCastExactApplication
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart RecoverySourceSeed
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def inputCastExactApplication (x : Δ.Elements) := context_application
  (Γ := Δ) (Δ := Δ)
  (A := reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (oldIndex a f E t σ ≫ newFields a σ))
  (B := reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ)))
  (C := Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)))
  (D := reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ)))
  rfl HEq.rfl HEq.rfl
  (@Iso.hom (Family Δ) _
    (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (oldIndex a f E t σ ≫ newFields a σ))
    (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
      (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ)))
    (newIndexCast a f E s t σ))
  (@Iso.hom (Family Δ) _
    (Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)))
    (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
      (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ)))
    (newIndexCast a f E s t σ)) HEq.rfl x x HEq.rfl
  ((preservationInput a σ f E s t P).val x) ((preservationInput a σ f E s t P).val x) HEq.rfl
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end InputCastExactApplication

section InputCastExactBody
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def inputCastExactBody (x : Δ.Elements) := heq_of_eq (congrArg
  (fun z => (((witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (s.reindex σ) (t.reindex σ)).hom.app x z).val)) (eq_of_heq (inputCastExactApplication a f E s t σ P x)))
set_option linter.defProp false in
noncomputable def normalizedExactBody (x : Δ.Elements) :=
  (inputCastExactBody a f E s t σ P x).symm.trans (wholeBodyObservation a f E s t σ P x)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end InputCastExactBody

section ExactAdapterApplied
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies SmallUniverse
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def exactAdapterApplied := compositeRawAdapter a f E s t σ P (fun x => normalizedExactBody a f E s t σ P x)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end ExactAdapterApplied

section PathReindexBeta
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {a b : Term A}
theorem reindex_iso_beta (p : Term (homogeneousPath A a b)) (σ : Δ ⟶ Γ) :
    Term.map (homogeneousReindexIso A a b σ).hom (p.reindex σ) = homogeneousReindex p σ := rfl
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end PathReindexBeta

section InverseObserved
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
theorem inverse_observed (i : A ≅ B) (x : Term A) (y : Term B)
    (h : Term.map i.hom x = y) : x = Term.map i.inv y :=
  (Term.map_iso_roundtrip i x).symm.trans (congrArg (Term.map i.inv) h)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end InverseObserved

section InputInverseLiteral
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def inputObservedLiteral :=
  (exactAdapterApplied a f E s t σ P).trans (reindex_iso_beta P σ)
set_option linter.defProp false in
noncomputable def inputInverseLiteral := inverse_observed
  (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)) _ _
  (inputObservedLiteral a f E s t σ P)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end InputInverseLiteral

section MapFamilyObservation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B C D : Family Γ}
theorem map_family_heq (hA : A = C) (hB : B = D)
    (f : A ⟶ B) (g : C ⟶ D) (hf : HEq f g)
    (p : Term A) (q : Term C) (hp : HEq p q) : HEq (Term.map f p) (Term.map g q) := by
  cases hA
  cases hB
  cases eq_of_heq hf
  cases eq_of_heq hp
  rfl
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end MapFamilyObservation

section InputMapPresentation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def inputMapPresentation := map_family_heq
  (A := Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)))
  (B := reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ)))
  (C := reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (oldIndex a f E t σ ≫ newFields a σ))
  (D := reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ)))
  rfl rfl
  (@Iso.hom (Family Δ) _
    (Functor.comp (oldIndex a f E t σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (newFields a σ)))
    (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
      (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ)))
    (newIndexCast a f E s t σ))
  (newIndexCast a f E s t σ).hom HEq.rfl
  (preservationInput a σ f E s t P) (preservationInput a σ f E s t P) HEq.rfl
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end InputMapPresentation

section PreservationInputNaturality
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryCanonicalInput
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
open RecoverySuppliedWhole RecoveryPointedFields RecoverySuppliedChart
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem preservation_input :
    Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P) =
      Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)).inv
        (homogeneousReindex P σ) :=
  (eq_of_heq (inputMapPresentation a f E s t σ P)).symm.trans (inputInverseLiteral a f E s t σ P)
end SquareKit.Cubical.Presheaf.RecoveryCanonicalInput

end PreservationInputNaturality
