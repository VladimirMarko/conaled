import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeComparison

/- SuppliedWholeChart -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
noncomputable def wholeChart := RecoveryWholeValues.normalizeMap
  (objects .carrier _) (sourceObject .carrier a s) (targetObject .carrier a)
  (dataIndex a f E t) (objectsReindexIso .carrier (dataIndex a f E t)).hom
  (objectOf .carrier a s) (objectOf .carrier a t) (source_object_at a f E s t) (target_object_at a f E t)
theorem wholeChart_apply (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t)) :
    Term.map (wholeChart a f E s t)
      (Term.map (Functor.whiskerLeft (dataIndex a f E t).mapElements (preservationToWhole .carrier a s))
        (Term.map (witnessIso a f E s t).inv P)) = suppliedPath a f E s t P :=
  RecoveryWholeValues.normalizeMap_apply _ _ _ _ _ _ _ _ _ _
variable (σ : Δ ⟶ Γ)
noncomputable def comparisonChart :=
  (eqToIso (congrArg (reindex (homogeneousPath (objects .carrier _)
    (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))))
      (new_index a f E t σ))).hom ≫
    wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedReorderedData -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def structured := sigmaIntro (equivSections _ _ ⟨f,E⟩)
  (Term.map (suppliedEquivalenceFiberIso .carrier f E s t).inv P)
noncomputable def relationWitness := Term.map (relationAtIso .carrier a a s t).inv (structured a f E s t P)
noncomputable def relationIndex := pair (A := relation .carrier a s) (pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier a t)) (relationWitness a f E s t P)
noncomputable def rawPoint : Term (carrierBase a) := sigmaIntro (SmallUniverse.term a)
  (Term.map (equivReindexIso
    (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
    (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
    (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a))).inv
    (equivSections _ _ ⟨f,E⟩))
noncomputable def rawDataIndex : Γ ⟶ total (targetData .carrier a) := pair (pair (𝟙 Γ) (rawPoint a f E)) t
theorem rawPoint_eq : rawPoint a f E = carrierPointOf a ⟨f,E⟩ :=
  congrArg (sigmaIntro (SmallUniverse.term a))
    (equivReindexIso_inv_encode
      (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
      (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
      (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a)) f E)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedReorderedBase -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
variable (q : Term (reindex (relation .carrier a s) (pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier a t))))
noncomputable def relationPoint : Term (carrierBase a) :=
  let F := Exchange.witnesses (SmallUniverse.NativeUnivalence.basedEquivalences a) (objectFields .carrier (Γ := Γ))
  let R := reindex (exchangedWitnesses .carrier a s)
    (Exchange.swap (SmallUniverse.NativeUnivalence.basedEquivalences a) (objectFields .carrier (Γ := Γ)))
  let τ := pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier a t)
  sigmaIntro (SmallUniverse.term a) (sigmaFst (Term.map (eqToIso (sigma_reindex F R τ)).hom q))
noncomputable def relationData : Γ ⟶ total (targetData .carrier a) := pair (pair (𝟙 Γ) (relationPoint a s t q)) t
theorem generic_index :
    pair (A := relation .carrier a s) (pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier a t)) q ≫
      Reordered.dataIndex .carrier a s = relationData a s t q := by
  ext x z
  rfl
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedRelationPoint -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] relationAtIso equivReindexIso
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
noncomputable def pointFromStructured (w : Term (equivalences .carrier s t)) : Term (carrierBase a) :=
  sigmaIntro (SmallUniverse.term a)
    (Term.map (equivReindexIso
      (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
      (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
      (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a))).inv (sigmaFst w))
theorem relation_point (w : Term (equivalences .carrier s t)) :
    relationPoint a s t (Term.map (relationAtIso .carrier a a s t).inv w) = pointFromStructured a s t w := by
  apply Term.ext
  intro x
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (relationAtIso_inv_equivalence_canonical .carrier a a s t x (w.val x))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedRelationData -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
noncomputable def dataFromStructured (w : Term (equivalences .carrier s t)) : Γ ⟶ total (targetData .carrier a) :=
  pair (pair (𝟙 Γ) (pointFromStructured a s t w)) t
theorem relation_data (w : Term (equivalences .carrier s t)) :
    relationData a s t (Term.map (relationAtIso .carrier a a s t).inv w) = dataFromStructured a s t w := by
  ext x z
  apply Sigma.ext
  · exact congrArg (fun p : Term (carrierBase a) =>
      (⟨z, p.val (Γ.elementsMk x z)⟩ : (total (carrierBase a)).obj x)) (relation_point a s t w)
  · rfl
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedEncodedIndex -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] equivSections equivReindexIso suppliedEquivalenceFiberIso
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
noncomputable def indexFromEncoded (q : Term (equiv (liftedDecode a) (liftedDecode a))) : Γ ⟶ total (targetData .carrier a) :=
  pair (pair (𝟙 Γ) (sigmaIntro (SmallUniverse.term a)
    (Term.map (equivReindexIso
      (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
      (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
      (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a))).inv q))) t
theorem dataFromStructured_eq (w : Term (equivalences .carrier s t)) :
    dataFromStructured a s t w = indexFromEncoded a t (sigmaFst w) := rfl
variable (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem structured_first : sigmaFst (structured a f E s t P) = equivSections _ _ ⟨f,E⟩ := by
  unfold structured
  exact sigmaFst_intro _ _
theorem rawDataIndex_eq : rawDataIndex a f E t = indexFromEncoded a t (equivSections _ _ ⟨f,E⟩) := rfl
theorem data_from_structured : dataFromStructured a s t (structured a f E s t P) = rawDataIndex a f E t :=
  (dataFromStructured_eq a s t (structured a f E s t P)).trans
    ((congrArg (indexFromEncoded a t) (structured_first a s t f E P)).trans (rawDataIndex_eq a t f E).symm)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedIndexEncoding -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] equivSections equivReindexSections equivReindexIso
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (t : Term (liftedDecode a))
noncomputable def indexFromReindexed
    (q : Term (reindex (SmallUniverse.NativeUnivalence.basedEquivalences a)
      (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a)))) : Γ ⟶ total (targetData .carrier a) :=
  pair (pair (𝟙 Γ) (sigmaIntro (SmallUniverse.term a) q)) t
theorem encoded_index (q : Term (equiv (liftedDecode a) (liftedDecode a))) :
    indexFromEncoded a t q = indexFromReindexed a t
      (Term.map (equivReindexIso
        (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
        (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
        (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a))).inv q) := rfl
variable (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
theorem raw_data_index : rawDataIndex a f E t = dataIndex a f E t :=
  (rawDataIndex_eq a t f E).trans
    ((encoded_index a t (equivSections _ _ ⟨f,E⟩)).trans
      (congrArg (indexFromReindexed a t)
        (equivReindexIso_inv_encode
          (liftedDecode (SmallUniverse.NativeUnivalence.movingSource a))
          (liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ)))
          (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term a)) f E)))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedDataIndexFinal -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem data_index : relationIndex a f E s t P ≫ Reordered.dataIndex .carrier a s = dataIndex a f E t :=
  (generic_index a s t (relationWitness a f E s t P)).trans
    ((relation_data a s t (structured a f E s t P)).trans
      ((data_from_structured a s t f E P).trans (raw_data_index a t f E)))
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedReorderedWitness -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def reorderedWitness : Term (reindex (preservationWitnesses .carrier a s) (dataIndex a f E t)) :=
  Term.map (eqToIso (congrArg (reindex (preservationWitnesses .carrier a s)) (data_index a s t f E P))).hom
    (Term.reindex (Reordered.witness .carrier a s) (relationIndex a f E s t P))
noncomputable def witnessObservation := Term.map (witnessIso a f E s t).hom (reorderedWitness a s t f E P)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedPathValues -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
theorem supplied_values {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    ((suppliedPath a f E s t P).val x).val.val h r =
      (objectsReindexIso .carrier (dataIndex a f E t)).hom.app y
        ((((preservationToWhole .carrier a s).app ((dataIndex a f E t).mapElements.obj x)
          ((Term.map (witnessIso a f E s t).inv P).val x)).val.val
            ((dataIndex a f E t).mapElements.map h) r)) :=
  RecoveryWholeValues.normalize_value (objects .carrier _) (sourceObject .carrier a s) (targetObject .carrier a)
    (dataIndex a f E t) (objectsReindexIso .carrier (dataIndex a f E t)).hom
    (objectOf .carrier a s) (objectOf .carrier a t) (source_object_at a f E s t) (target_object_at a f E t)
    (Term.map (Functor.whiskerLeft (dataIndex a f E t).mapElements (preservationToWhole .carrier a s))
      (Term.map (witnessIso a f E s t).inv P)) h r
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- CarrierObjectsValue -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryWholeValues
open CategoryTheory StructureIdentity.Native
universe u
variable {Γ Δ : Context.{u+1}} (σ : Δ ⟶ Γ)
theorem objects_hom_value (x : Δ.Elements) (z : (reindex (objects .carrier Γ) σ).obj x) :
    (objectsReindexIso .carrier σ).hom.app x z = z := rfl
theorem objects_inv_value (x : Δ.Elements) (z : (objects .carrier Δ).obj x) :
    (objectsReindexIso .carrier σ).inv.app x z = z := rfl
end SquareKit.Cubical.Cartesian.RecoveryWholeValues
end

/- WholeChartIndexValue -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ Δ : Context.{u+1}} (C : Family Γ) (a b : Term C) (σ τ : Δ ⟶ Γ) (e : σ = τ)
theorem index_chart_value
    (p : Term (reindex (homogeneousPath C a b) σ))
    {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y) :
    HEq (((Term.map (eqToIso (congrArg (reindex (homogeneousPath C a b)) e)).hom p).val x).val.val (τ.mapElements.map h) r)
      ((p.val x).val.val (σ.mapElements.map h) r) := by
  cases e
  rfl
end SquareKit.Cubical.Cartesian.RecoveryWholeValues
end

/- SuppliedChartValues -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
theorem wholeChart_values
    (p : Term (reindex (homogeneousPath (objects .carrier _) (sourceObject .carrier a s) (targetObject .carrier a)) (dataIndex a f E t)))
    {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    ((Term.map (wholeChart a f E s t) p).val x).val.val h r =
      (p.val x).val.val ((dataIndex a f E t).mapElements.map h) r := by
  have e := RecoveryWholeValues.normalizeMap_apply (objects .carrier _) (sourceObject .carrier a s) (targetObject .carrier a)
    (dataIndex a f E t) (objectsReindexIso .carrier (dataIndex a f E t)).hom
    (objectOf .carrier a s) (objectOf .carrier a t) (source_object_at a f E s t) (target_object_at a f E t) p
  have v := RecoveryWholeValues.normalize_value (objects .carrier _) (sourceObject .carrier a s) (targetObject .carrier a)
    (dataIndex a f E t) (objectsReindexIso .carrier (dataIndex a f E t)).hom
    (objectOf .carrier a s) (objectOf .carrier a t) (source_object_at a f E s t) (target_object_at a f E t) p h r
  rw [RecoveryWholeValues.objects_hom_value] at v
  exact (congrArg (fun q => (q.val x).val.val h r) e).trans v
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedComparisonChartStages -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
variable (p : Term (reindex (reindex (homogeneousPath (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))) (newFields a σ)) (oldIndex a f E t σ)))
  {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def comparison_cast_values := RecoveryWholeValues.index_chart_value
  (objects .carrier _) (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))
  (oldIndex a f E t σ ≫ newFields a σ)
  (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex t σ))
  (new_index a f E t σ) p h r
set_option linter.defProp false in
noncomputable def comparison_normalize_values := wholeChart_values
  (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)
  (Term.map (eqToIso (congrArg (reindex (homogeneousPath (objects .carrier _)
    (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))))
      (new_index a f E t σ))).hom p) h r

end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedComparisonChartJoin -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
variable (p : Term (reindex (reindex (homogeneousPath (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))) (newFields a σ)) (oldIndex a f E t σ)))
  {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def comparison_chart_join :=
  (heq_of_eq (comparison_normalize_values a σ f E s t p h r)).trans
    (comparison_cast_values a σ f E s t p h r)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- TermMapCompose -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B C : Family Γ}
theorem map_composed (f : A ⟶ B) (g : B ⟶ C) (p : Term A) :
    Term.map (f ≫ g) p = Term.map g (Term.map f p) := rfl
end SquareKit.Cubical.Cartesian.RecoveryWholeValues
end

/- SuppliedComparisonChartComposition -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
variable (p : Term (reindex (reindex (homogeneousPath (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))) (newFields a σ)) (oldIndex a f E t σ)))
  {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def comparisonChart_composition := RecoveryWholeValues.map_composed
  (eqToIso (congrArg (reindex (homogeneousPath (objects .carrier _)
    (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))))
      (new_index a f E t σ))).hom
  (wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (Term.reindex s σ) (Term.reindex t σ)) p
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end

/- SuppliedComparisonObservation -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
variable (p : Term (reindex (reindex (homogeneousPath (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (Term.reindex s σ)) (targetObject .carrier (σ ≫ a))) (newFields a σ)) (oldIndex a f E t σ)))
  {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def comparisonChart_observation :=
  (heq_of_eq (congrArg (fun q => (q.val x).val.val h r) (comparisonChart_composition a σ f E s t p))).trans
    (comparison_chart_join a σ f E s t p h r)
end SquareKit.Cubical.Cartesian.RecoverySuppliedWhole
end
