import Examples.RestrictedGroupNerveNaturality.Original.FieldReconstruction
import Examples.RestrictedGroupNerveNaturality.Original.SuppliedPaths
import Examples.RestrictedGroupNerveNaturality.Original.WholePreservation

section SuppliedPathValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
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
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedPathValues

section CarrierObjectsValue
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory StructureIdentity.Native
universe u
variable {Γ Δ : Context.{u+1}} (σ : Δ ⟶ Γ)
theorem objects_hom_value (x : Δ.Elements) (z : (reindex (objects .carrier Γ) σ).obj x) :
    (objectsReindexIso .carrier σ).hom.app x z = z := rfl
theorem objects_inv_value (x : Δ.Elements) (z : (objects .carrier Δ).obj x) :
    (objectsReindexIso .carrier σ).inv.app x z = z := rfl
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end CarrierObjectsValue

section WholeChartIndexValue
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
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
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end WholeChartIndexValue

section SuppliedChartValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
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
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedChartValues

section SuppliedComparisonChartStages
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
variable (p : Term (reindex (reindex (homogeneousPath (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))) (newFields a σ)) (oldIndex a f E t σ)))
  {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def comparison_cast_values := RecoveryWholeValues.index_chart_value
  (objects .carrier _) (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))
  (oldIndex a f E t σ ≫ newFields a σ)
  (dataIndex (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (t.reindex σ))
  (new_index a f E t σ) p h r
set_option linter.defProp false in
noncomputable def comparison_normalize_values := wholeChart_values
  (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)
  (Term.map (eqToIso (congrArg (reindex (homogeneousPath (objects .carrier _)
    (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))))
      (new_index a f E t σ))).hom p) h r

end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedComparisonChartStages

section SuppliedComparisonChartJoin
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
variable (p : Term (reindex (reindex (homogeneousPath (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))) (newFields a σ)) (oldIndex a f E t σ)))
  {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def comparison_chart_join :=
  (heq_of_eq (comparison_normalize_values a σ f E s t p h r)).trans
    (comparison_cast_values a σ f E s t p h r)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedComparisonChartJoin

section TermMapCompose
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B C : Family Γ}
theorem map_composed (f : A ⟶ B) (g : B ⟶ C) (p : Term A) :
    Term.map (f ≫ g) p = Term.map g (Term.map f p) := rfl
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end TermMapCompose

section SuppliedComparisonChartComposition
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
variable (p : Term (reindex (reindex (homogeneousPath (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))) (newFields a σ)) (oldIndex a f E t σ)))
  {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def comparisonChart_composition := RecoveryWholeValues.map_composed
  (eqToIso (congrArg (reindex (homogeneousPath (objects .carrier _)
    (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))))
      (new_index a f E t σ))).hom
  (wholeChart (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ) (s.reindex σ) (t.reindex σ)) p
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedComparisonChartComposition

section SuppliedComparisonObservation
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
variable (p : Term (reindex (reindex (homogeneousPath (objects .carrier _)
  (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))) (newFields a σ)) (oldIndex a f E t σ)))
  {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def comparisonChart_observation :=
  (heq_of_eq (congrArg (fun q => (q.val x).val.val h r) (comparisonChart_composition a σ f E s t p))).trans
    (comparison_chart_join a σ f E s t p h r)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedComparisonObservation

section WholeIsoValue
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ : Context.{u}} {R S C : Family Γ} {a b c d : Term C}
theorem aligned_iso_value (i : R ≅ homogeneousPath C a b) (j : S ≅ homogeneousPath C c d)
    (ha : a = c) (hb : b = d) {x y : Γ.Elements} (p : R.obj x)
    (h : x ⟶ y) (r : (interval Γ).obj y) :
    ((j.hom.app x ((i ≪≫ eqToIso (congrArg₂ (homogeneousPath C) ha hb) ≪≫ j.symm).hom.app x p)).val.val h r) =
      (i.hom.app x p).val.val h r := by
  change ((j.hom.app x (j.inv.app x ((eqToIso (congrArg₂ (homogeneousPath C) ha hb)).hom.app x (i.hom.app x p)))).val.val h r) = _
  rw [j.inv_hom_id_app_apply]
  cases ha
  cases hb
  rfl
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end WholeIsoValue

section WholeMapCancel
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B C D : Family Γ}
theorem cancel_input (i : A ≅ B) (f : A ⟶ C) (g : C ⟶ D) (x : Γ.Elements) (p : A.obj x) :
    ((i.inv ≫ f ≫ g).app x (i.hom.app x p)) = g.app x (f.app x p) := by
  change g.app x (f.app x (i.inv.app x (i.hom.app x p))) = _
  rw [i.hom_inv_id_app_apply]
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end WholeMapCancel

section ActualWholeIsoValue
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
variable {x y : (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))).Elements}
  (p : (reindex (homogeneousPath (objects .carrier _) (sourceObject .carrier a s) (targetObject .carrier a)) (oldFields a σ)).obj x)
  (h : x ⟶ y) (r : (interval _).obj y)
set_option linter.defProp false in
noncomputable def whole_iso_chart_value :=
  aligned_iso_value (oldWholeIso a σ s) (newWholeIso a σ s)
    (sourceObject_eq a σ s) (targetObject_eq a σ) p h r
theorem whole_iso_value :
    (((wholeIso a σ s).hom.app x p).val.val ((newFields a σ).mapElements.map h) r) =
      p.val.val ((oldFields a σ).mapElements.map h) r := by
  have e := whole_iso_chart_value a σ s p h r
  exact e
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end ActualWholeIsoValue

section ActualWholeMapValue
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ) (s : Term (liftedDecode a))
variable {x y : (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))).Elements}
  (p : (reindex (preservationWitnesses .carrier a s) (oldFields a σ)).obj x)
  (h : x ⟶ y) (r : (interval _).obj y)
theorem old_whole_value :
    (((oldWholeMap a σ s).app x ((preservationIso a σ s).hom.app x p)).val.val ((newFields a σ).mapElements.map h) r) =
      (((preservationToWhole .carrier a s).app ((oldFields a σ).mapElements.obj x) p).val.val ((oldFields a σ).mapElements.map h) r) := by
  have e := cancel_input (preservationIso a σ s)
    (Functor.whiskerLeft (oldFields a σ).mapElements (preservationToWhole .carrier a s)) (wholeIso a σ s).hom x p
  have v := whole_iso_value a σ s
    ((preservationToWhole .carrier a s).app ((oldFields a σ).mapElements.obj x) p) h r
  exact (congrArg (fun q => q.val.val ((newFields a σ).mapElements.map h) r) e).trans v
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end ActualWholeMapValue

section PointedReindexValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native
open Examples.RestrictedGroupNerveComparison
universe u
variable {Γ Δ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (s : Term (liftedDecode a)) (t : Term (liftedDecode b)) (σ : Δ ⟶ Γ)
theorem pointed_reindex_value
    (p : Term (homogeneousPath (objects .carrier Γ) (objectOf .carrier a s) (objectOf .carrier b t)))
    {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y) :
    ((PointedCarrierSubstitution.reindexPath a b s t σ p).val x).val.val h r =
      (p.val (σ.mapElements.obj x)).val.val (σ.mapElements.map h) r := by
  have e := normalize_value (objects .carrier Γ) (objectOf .carrier a s) (objectOf .carrier b t) σ
    (objectsReindexIso .carrier σ).hom
    (objectOf .carrier (σ ≫ a) (s.reindex σ)) (objectOf .carrier (σ ≫ b) (t.reindex σ))
    (objectOf_reindex .carrier a s σ) (objectOf_reindex .carrier b t σ) (p.reindex σ) h r
  rw [objects_hom_value] at e
  exact e
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end PointedReindexValues

section ReorderedSelectedValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
  (z : Term (objects .carrier Γ))
  (q : Term (reindex (relation .carrier a s) (pair (A := objects .carrier Γ) (𝟙 Γ) z)))
noncomputable def selectedRelation := pair (A := relation .carrier a s)
  (pair (A := objects .carrier Γ) (𝟙 Γ) z) q
noncomputable def selectedData := selectedRelation a s z q ≫ Reordered.dataIndex .carrier a s
noncomputable def selectedWitness := (Reordered.witness .carrier a s).reindex (selectedRelation a s z q)
theorem structured_values {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    ((Term.map (structuredMap .carrier a s z) q).val x).val.val h r =
      (((preservationToWhole .carrier a s).app ((selectedData a s z q).mapElements.obj x)
        ((selectedWitness a s z q).val x)).val.val ((selectedData a s z q).mapElements.map h) r) := by
  let τ := pair (A := objects .carrier Γ) (𝟙 Γ) z
  let R := relation .carrier a s
  let κ := Reordered.dataIndex .carrier a s
  have h₀ := structuredMap_values .carrier a s z h (q.val x) r
  have h₁ := reorderToPaths_values .carrier a s (preservationToWhole .carrier a s)
    (τ.mapElements.map h) (q.val x) r
  rw [RecoveryWholeValues.objects_hom_value, RecoveryWholeValues.objects_hom_value] at h₁
  have hy : extendObj R (τ.mapElements.obj y) (R.map (τ.mapElements.map h) (q.val x)) =
      (selectedRelation a s z q).mapElements.obj y :=
    congrArg (extendObj R (τ.mapElements.obj y)) (q.property h)
  have hv := RecoveryWholeFields.pi_value_heq
    (((preservationToWhole .carrier a s).app ((selectedData a s z q).mapElements.obj x)
      ((selectedWitness a s z q).val x)).val)
    (congrArg κ.mapElements.obj hy)
    (κ.mapElements.map (extendHom R (τ.mapElements.map h) (q.val x)))
    ((selectedData a s z q).mapElements.map h) HEq.rfl (r := r) (r' := r) HEq.rfl
  exact h₀.trans (h₁.trans (eq_of_heq hv))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end ReorderedSelectedValues

section ExplicitSelectedValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
attribute [local irreducible] relationAtIso structuredMap explicitMap preservationToWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (w : Term (equivalences .carrier s t))
theorem explicit_values {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    ((Term.map (explicitMap .carrier a s a t) w).val x).val.val h r =
      (((preservationToWhole .carrier a s).app
        ((selectedData a s (objectOf .carrier a t) (Term.map (relationAtIso .carrier a a s t).inv w)).mapElements.obj x)
        ((selectedWitness a s (objectOf .carrier a t) (Term.map (relationAtIso .carrier a a s t).inv w)).val x)).val.val
          ((selectedData a s (objectOf .carrier a t) (Term.map (relationAtIso .carrier a a s t).inv w)).mapElements.map h) r) :=
  (explicitMap_values .carrier a s a t h (w.val x) r).trans
    (structured_values a s (objectOf .carrier a t) (Term.map (relationAtIso .carrier a a s t).inv w) h r)
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end ExplicitSelectedValues

section WholeInputRetag
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}} (A C : Family Γ) (a b : Term C)
  (f : A ⟶ homogeneousPath C a b) (σ τ : Δ ⟶ Γ) (e : σ = τ)
theorem input_value (p : Term (reindex A σ)) (q : Term (reindex A τ))
    (hp : Term.map (eqToIso (congrArg (reindex A) e)).hom p = q)
    {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y) :
    HEq (((f.app (σ.mapElements.obj x) (p.val x)).val.val (σ.mapElements.map h) r))
      (((f.app (τ.mapElements.obj x) (q.val x)).val.val (τ.mapElements.map h) r)) := by
  cases e
  change p = q at hp
  subst q
  rfl
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end WholeInputRetag

section SuppliedInputValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
attribute [local irreducible] relationAtIso structuredMap explicitMap preservationToWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def selected_input_value
    (hw : reorderedWitness a s t f E P = Term.map (witnessIso a f E s t).inv P)
    {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  RecoveryWholeValues.input_value (preservationWitnesses .carrier a s)
    (objects .carrier _) (sourceObject .carrier a s) (targetObject .carrier a)
    (preservationToWhole .carrier a s)
    (relationIndex a f E s t P ≫ Reordered.dataIndex .carrier a s) (dataIndex a f E t)
    (data_index a s t f E P)
    ((Reordered.witness .carrier a s).reindex (relationIndex a f E s t P))
    (Term.map (witnessIso a f E s t).inv P) hw h r
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedInputValues

section SuppliedValueStages
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
attribute [local irreducible] relationAtIso structuredMap explicitMap preservationToWhole
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s t : Term (liftedDecode a))
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def supplied_selected_values
    {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  explicit_values a s t (structured a f E s t P) h r
set_option linter.defProp false in
noncomputable def supplied_normalized_values
    {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  (supplied_values a s t f E P h r).trans
    (RecoveryWholeValues.objects_hom_value (dataIndex a f E t) y
      ((((preservationToWhole .carrier a s).app ((dataIndex a f E t).mapElements.obj x)
          ((Term.map (witnessIso a f E s t).inv P).val x)).val.val
            ((dataIndex a f E t).mapElements.map h) r)))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedValueStages

section SuppliedOldValues
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
noncomputable def oldComparisonTerm := Term.map
  (Functor.whiskerLeft (oldIndex a f E t σ).mapElements (oldWholeMap a σ s))
  (preservationInput a σ f E s t P)
noncomputable def oldComparisonPath := Term.map (comparisonChart a f E s t σ) (oldComparisonTerm a σ f E s t P)
variable {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def oldChartObservation := comparisonChart_observation a σ f E s t (oldComparisonTerm a σ f E s t P) h r
set_option linter.defProp false in
noncomputable def oldMapObservation := RecoveryWholeValues.old_whole_value a σ s
  (x := (oldIndex a f E t σ).mapElements.obj x)
  (((Term.map (witnessIso a f E s t).inv P).reindex σ).val x)
  ((oldIndex a f E t σ).mapElements.map h) r
set_option linter.defProp false in
noncomputable def oldSuppliedObservation := supplied_normalized_values a s t f E P (σ.mapElements.map h) r
set_option linter.defProp false in
noncomputable def oldReindexObservation := RecoveryWholeValues.pointed_reindex_value a a s t σ (suppliedPath a f E s t P) h r
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedOldValues

section SuppliedOldJoin
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
variable {x y : Δ.Elements} (h : x ⟶ y) (r : (interval Δ).obj y)
set_option linter.defProp false in
noncomputable def oldEndpointObservation :=
  (oldChartObservation a σ f E s t P h r).trans
    ((heq_of_eq (oldMapObservation a σ f E s t P h r)).trans
      ((heq_of_eq (oldSuppliedObservation a σ f E s t P h r).symm).trans
        (heq_of_eq (oldReindexObservation a σ f E s t P h r).symm)))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedOldJoin

section WholeTermExt
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeValues
open CategoryTheory
universe u
variable {Γ : Context.{u}} (A : Family Γ) (a b : Term A)
theorem term_ext (p q : Term (homogeneousPath A a b))
    (e : ∀ {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y),
      (p.val x).val.val h r = (q.val x).val.val h r) : p = q := by
  apply Term.ext
  intro x
  apply Subtype.ext
  apply PiElement.ext
  intro y h r
  exact e h r
end SquareKit.Cubical.Presheaf.RecoveryWholeValues

end WholeTermExt

section SuppliedOldEndpointLiteral
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySuppliedWhole
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryPointedFields RecoveryActualWhole
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f) (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))
set_option linter.defProp false in
noncomputable def oldEndpointLiteral := RecoveryWholeValues.term_ext (objects .carrier Δ)
  (objectOf .carrier (σ ≫ a) (s.reindex σ)) (objectOf .carrier (σ ≫ a) (t.reindex σ))
  _ _
  (fun {x y} h r => eq_of_heq (oldEndpointObservation a σ f E s t P (x := x) (y := y) h r))
end SquareKit.Cubical.Presheaf.RecoverySuppliedWhole

end SuppliedOldEndpointLiteral
