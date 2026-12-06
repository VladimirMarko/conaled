import Examples.RestrictedGroupNerveNaturality.Original.ActualWholeMaps
import Examples.RestrictedGroupNerveNaturality.Original.SourceInputCharts
import Examples.RestrictedGroupNerveNaturality.Original.SuppliedPaths
import Examples.RestrictedGroupNerveNaturality.Original.SuppliedValues

section IndexedMapCast
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} (A B : Family Γ) (f : A ⟶ B) (σ τ : Δ ⟶ Γ) (e : σ = τ)
theorem map_index_cast (p : Term (reindex A σ)) :
    Term.map (eqToIso (congrArg (reindex B) e)).hom
      (Term.map (Functor.whiskerLeft σ.mapElements f) p) =
    Term.map (Functor.whiskerLeft τ.mapElements f)
      (Term.map (eqToIso (congrArg (reindex A) e)).hom p) := by
  cases e
  rfl
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end IndexedMapCast

section IndexedChartMap
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} (A B : Family Γ) (C : Family Δ)
  (f : A ⟶ B) (σ τ : Δ ⟶ Γ) (e : σ = τ) (g : reindex B τ ⟶ C)
theorem map_chart_index (p : Term (reindex A σ)) :
    Term.map ((eqToIso (congrArg (reindex B) e)).hom ≫ g)
      (Term.map (Functor.whiskerLeft σ.mapElements f) p) =
    Term.map g (Term.map (Functor.whiskerLeft τ.mapElements f)
      (Term.map (eqToIso (congrArg (reindex A) e)).hom p)) :=
  (map_composed _ _ _).trans (congrArg (Term.map g) (map_index_cast A B f σ τ e p))
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end IndexedChartMap

section WitnessChartObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {R C : Family Γ} {s t s' t' : Term C}
theorem chart_hom_body (i : R ≅ homogeneousPath C s t) (hs : s = s') (ht : t = t')
    (c : R ≅ homogeneousPath C s' t')
    (hc : c = i ≪≫ eqToIso (congrArg₂ (homogeneousPath C) hs ht))
    (x : Γ.Elements) (p : R.obj x) :
    (c.hom.app x p).val = (i.hom.app x p).val := by
  cases hc
  cases hs
  cases ht
  rfl
theorem chart_inv_body (i : R ≅ homogeneousPath C s t) (hs : s = s') (ht : t = t')
    (c : R ≅ homogeneousPath C s' t')
    (hc : c = i ≪≫ eqToIso (congrArg₂ (homogeneousPath C) hs ht))
    (x : Γ.Elements) (p : (homogeneousPath C s' t').obj x) :
    (i.hom.app x (c.inv.app x p)).val = p.val := by
  have h := chart_hom_body i hs ht c hc x (c.inv.app x p)
  rw [c.inv_hom_id_app_apply] at h
  exact h.symm
end SquareKit.Cubical.Presheaf.RecoverySuppliedChart

end WitnessChartObservation

section SuppliedWitnessObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
set_option linter.defProp false in
noncomputable def witnessHomObservation := chart_hom_body (C := liftedDecode a) (s' := Term.map f s) (t' := t)
  (rawAlong a s (dataIndex a f E t))
  (congrArg₂ (fun k q => Term.map k q) (map_at a f E t) (source_at a f E s t))
  (target_at a f E t) (witnessIso a f E s t) rfl
set_option linter.defProp false in
noncomputable def witnessInvObservation := chart_inv_body (C := liftedDecode a) (s' := Term.map f s) (t' := t)
  (rawAlong a s (dataIndex a f E t))
  (congrArg₂ (fun k q => Term.map k q) (map_at a f E t) (source_at a f E s t))
  (target_at a f E t) (witnessIso a f E s t) rfl
end SquareKit.Cubical.Presheaf.RecoverySuppliedChart

end SuppliedWitnessObservation

section PathReindexObservation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {C : Family Γ} {s t s' t' : Term C}
theorem reindex_value_congr (σ : Δ ⟶ Γ) (x : Δ.Elements)
    (p : (homogeneousPath C s t).obj (σ.mapElements.obj x))
    (q : (homogeneousPath C s' t').obj (σ.mapElements.obj x)) (h : p.val = q.val) :
    ((homogeneousReindexIso C s t σ).hom.app x p).val =
      ((homogeneousReindexIso C s' t' σ).hom.app x q).val := by
  cases p
  cases q
  cases h
  rfl
end SquareKit.Cubical.Presheaf.RecoverySuppliedChart

end PathReindexObservation

section SuppliedWholeEvaluation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualPreservation
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def witnessAtOldIndex
    (P : Term (homogeneousPath (liftedDecode (σ ≫ a))
      (Term.map (Functor.whiskerLeft σ.mapElements f) (Term.reindex s σ)) (Term.reindex t σ))) :
    Term (reindex (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (newFields a σ)) (oldIndex a f E t σ)) :=
  Term.map (eqToIso (congrArg
    (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))) (new_index a f E t σ))).inv
    (Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
      (Term.reindex s σ) (Term.reindex t σ)).inv P)
noncomputable def compareSupplied
    (H : Term (homogeneousPath (reindex (mapMotive (σ ≫ a) (Term.reindex s σ))
      (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))) (mappedSeed a s σ) (seed (σ ≫ a) (Term.reindex s σ))))
    (P : Term (homogeneousPath (liftedDecode (σ ≫ a))
      (Term.map (Functor.whiskerLeft σ.mapElements f) (Term.reindex s σ)) (Term.reindex t σ))) :=
  RecoveryActualWholeMaps.atSub a σ s H (oldIndex a f E t σ) (witnessAtOldIndex a f E s t σ P)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedWholeEvaluation

section SuppliedChartContext
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole
universe u
variable {Γ Δ Ξ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
variable (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def castContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  reindex_cast_actual (Δ := Δ)
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)))
    (targetStructure .carrier (σ ≫ a))
    (oldIndex a f E t σ ≫ RecoveryPointedFields.newFields a σ)
    (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ)) (new_index a f E t σ)
    (eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)))
      (new_index a f E t σ))) rfl x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((oldIndex a f E t σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def chartContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  chart_comparison_actual (Δ := Δ)
    (rawAlong a s (RecoveryPointedFields.oldFields a σ))
    (rawAlong (σ ≫ a) (Term.reindex s σ) (RecoveryPointedFields.newFields a σ))
    (RecoveryPointedFields.mappedSource_eq a σ s) (RecoveryPointedFields.target_eq a σ)
    (RecoveryPointedFields.preservationIso a σ s) rfl
    (oldIndex a f E t σ) x p
set_option linter.defProp false in
noncomputable def composeContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  composition_element (Ξ := Δ)
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)))
    (targetStructure .carrier (σ ≫ a))
    (RecoveryPointedFields.newFields a σ) (oldIndex a f E t σ) x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((oldIndex a f E t σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def oldComposeContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  composition_element (Ξ := Δ)
    (reindex (targetCarrier a) (projection (targetData .carrier a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s))
    (targetStructure .carrier a)
    (RecoveryPointedFields.oldFields a σ) (oldIndex a f E t σ) x p
set_option linter.defProp false in
noncomputable def preservationContextual (x : Δ.Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (σ ≫ dataIndex a f E t)).obj x) :=
  (castContextual a f E s t σ x p).trans (heq_of_eq
    ((composeContextual a f E s t σ x p).trans ((chartContextual a f E s t σ x p).trans
      (oldComposeContextual a f E s t σ x p).symm)))
end SquareKit.Cubical.Presheaf.RecoverySuppliedChart

end SuppliedChartContext

section SuppliedChartOld
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def oldWitness := Term.map (witnessIso a f E s t).inv P
set_option linter.defProp false in
noncomputable def oldDataComposition (x : Δ.Elements) :=
  composition_element
    (reindex (targetCarrier a) (projection (targetData .carrier a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s))
    (targetStructure .carrier a) (dataIndex a f E t) σ x
    ((oldWitness a f E s t P).val (σ.mapElements.obj x))
set_option linter.defProp false in
noncomputable def oldWitnessReindexObservation (x : Δ.Elements) :=
  reindex_value_congr (C := liftedDecode a) σ x
    ((rawAlong a s (dataIndex a f E t)).hom.app (σ.mapElements.obj x)
      ((witnessIso a f E s t).inv.app (σ.mapElements.obj x) (P.val (σ.mapElements.obj x))))
    (P.val (σ.mapElements.obj x))
    (witnessInvObservation a f E s t (σ.mapElements.obj x) (P.val (σ.mapElements.obj x)))
set_option linter.defProp false in
noncomputable def oldBodyObservation (x : Δ.Elements) :=
  (oldDataComposition a f E s t σ P x).trans (oldWitnessReindexObservation a f E s t σ P x)
end SquareKit.Cubical.Presheaf.RecoverySuppliedChart

end SuppliedChartOld

section WitnessThroughCast
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole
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
end SquareKit.Cubical.Presheaf.RecoverySuppliedChart

end WitnessThroughCast

section SuppliedChartNew
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedChart
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
open RecoverySourceSeed RecoverySuppliedWhole RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def newIndexCast := eqToIso (congrArg
  (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))) (new_index a f E t σ))
noncomputable def newWitnessChart :
    reindex (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
      (newFields a σ)) (oldIndex a f E t σ) ≅
    homogeneousPath (liftedDecode (σ ≫ a))
      (Term.map (A := liftedDecode (σ ≫ a)) (B := liftedDecode (σ ≫ a))
        (Functor.whiskerLeft σ.mapElements f) (Term.reindex s σ)) (Term.reindex t σ) :=
  newIndexCast a f E s t σ ≪≫
    witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)
variable (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def observedInput :=
  Term.map (witnessIso (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ)).hom
    (Term.map (newIndexCast a f E s t σ).hom (preservationInput a σ f E s t P))
set_option linter.defProp false in
noncomputable def newWitnessObservation (x : Δ.Elements) :=
  witnessHomObservation (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
    (Term.reindex s σ) (Term.reindex t σ) x
    ((newIndexCast a f E s t σ).hom.app x ((preservationInput a σ f E s t P).val x))
set_option linter.defProp false in
noncomputable def newCastWitnessObservation (x : Δ.Elements) :=
  witnessRawThroughCast (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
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
end SquareKit.Cubical.Presheaf.RecoverySuppliedChart

end SuppliedChartNew
