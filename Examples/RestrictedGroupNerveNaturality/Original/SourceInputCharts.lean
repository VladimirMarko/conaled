import Examples.RestrictedGroupNerveNaturality.Original.PreservationRecords

section SourceSeedIso
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
theorem target_at_point :
    reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)) = liftedDecode a := rfl

theorem endpoint_body {C : Family Γ} {s t s' t' : Term C}
    (hs : s = s') (ht : t = t') (p : Term (homogeneousPath C s t)) :
    pathApp (Term.map (eqToIso (congrArg₂ (homogeneousPath C) hs ht)).hom p) = pathApp p := by
  cases hs
  cases ht
  rfl

theorem carrier_cast_body {C : Family Γ} {f g f' g' : C ⟶ C}
    (hf : f = f') (hg : g = g') (s t : Term C)
    (p : Term (preserves .carrier f g s t)) :
    pathApp (Term.map (eqToIso (congrArg₂ (fun f g => preserves .carrier f g s t) hf hg)).hom p) =
      pathApp p := by
  cases hf
  cases hg
  rfl

theorem inverse_body {C : Family Γ} {s t s' t' : Term C}
    (e : homogeneousPath C s t ≅ homogeneousPath C s' t')
    (h : ∀ p, pathApp (Term.map e.hom p) = pathApp p)
    (p : Term (homogeneousPath C s' t')) :
    pathApp (Term.map e.inv p) = pathApp p := by
  have hp := h (Term.map e.inv p)
  have hc : Term.map e.hom (Term.map e.inv p) = p :=
    Term.ext (fun x => e.inv_hom_id_app_apply x (p.val x))
  rw [hc] at hp
  exact hp.symm

variable (s : Term (liftedDecode a))
theorem field_path_body (p : Term (identityFieldPath .carrier a s)) :
    pathApp (Term.map (identityFieldPathIso .carrier a s).hom p) = pathApp p := by
  unfold identityFieldPathIso
  exact endpoint_body (by rfl) (by rfl) p

noncomputable def rawPath (p : Term (reindex (preservationWitnesses .carrier a s)
    (identityFieldBase .carrier a))) :=
  Term.map (preservesReindexIso .carrier
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).1)
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).2.selectedInverse)
    (sourceStructure .carrier a s) (targetStructure .carrier a) (identityFieldBase .carrier a)).hom p

theorem witness_body (p : Term (reindex (preservationWitnesses .carrier a s)
    (identityFieldBase .carrier a))) :
    pathApp (Term.map (identityWitnessIso .carrier a s).hom p) = pathApp (rawPath a s p) := by
  unfold identityWitnessIso
  exact carrier_cast_body
    (congrArg (fun f => Functor.whiskerLeft
      (projection (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))).mapElements f)
      (carrierEquivalence_map_at a))
    (congrArg (fun f => Functor.whiskerLeft
      (projection (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))).mapElements f)
      (carrierEquivalence_inverse_at a)) _ _ (rawPath a s p)


theorem seed_body (p : Term (reindex (preservationWitnesses .carrier a s)
    (identityFieldBase .carrier a))) :
    pathApp (Term.map (RecoveryActualPreservation.seedIso a s).hom p) =
      pathApp (rawPath a s p) :=
  (inverse_body (identityFieldPathIso .carrier a s) (field_path_body a s)
    (Term.map (identityWitnessIso .carrier a s).hom p)).trans (witness_body a s p)

end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedIso

section SourceSeedReindex
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (σ : Δ ⟶ Γ)
noncomputable def pointFields := liftSub
  (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
  (pair (𝟙 Δ) ((carrierPoint a).reindex σ))
theorem old_point_fields : pointFields a σ ≫ RecoveryPointedFields.oldFields a σ =
    liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a := rfl

theorem new_point_fields : pointFields a σ ≫ RecoveryPointedFields.newFields a σ =
    identityFieldBase .carrier (σ ≫ a) := by
  ext x z

  apply Sigma.ext
  · exact congrArg (fun t : Term (carrierBase (σ ≫ a)) =>
      (⟨z.1, t.val (Δ.elementsMk x z.1)⟩ : (total (carrierBase (σ ≫ a))).obj x))
      (RecoveryCarrierBase.point_reindex a σ)
  · rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedReindex

section SourceSeedComparison
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def fieldPathComparison :
    reindex (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ) ≅
      identityFieldPath .carrier (σ ≫ a) (s.reindex σ) :=
  homogeneousReindexIso _ _ _ _

noncomputable def preservationAtPoint :
    reindex (reindex (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ) ≅
    reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (identityFieldBase .carrier (σ ≫ a)) :=
  Functor.isoWhiskerLeft (pointFields a σ).mapElements (RecoveryPointedFields.preservationIso a σ s) ≪≫
    eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)))
      (new_point_fields a σ))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedComparison

section SourceSeedEndpoints
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem identitySource_reindex :
    (identitySource .carrier a s).reindex (liftSub (liftedDecode a) σ) =
      identitySource .carrier (σ ≫ a) (s.reindex σ) := rfl
theorem identityTarget_reindex :
    (identityTarget .carrier a).reindex (liftSub (liftedDecode a) σ) =
      identityTarget .carrier (σ ≫ a) := rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedEndpoints

section SourceSeedPointwise
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}}
theorem endpoint_element {C : Family Γ} {s t s' t' : Term C}
    (hs : s = s') (ht : t = t') (x : Γ.Elements) (p : (homogeneousPath C s t).obj x) :
    ((eqToIso (congrArg₂ (homogeneousPath C) hs ht)).hom.app x p).val = p.val := by
  cases hs
  cases ht
  rfl

theorem carrier_cast_element {C : Family Γ} {f g f' g' : C ⟶ C}
    (hf : f = f') (hg : g = g') (s t : Term C)
    (x : Γ.Elements) (p : (preserves .carrier f g s t).obj x) :
    ((eqToIso (congrArg₂ (fun f g => preserves .carrier f g s t) hf hg)).hom.app x p).val =
      p.val := by
  cases hf
  cases hg
  rfl

theorem inverse_element {C : Family Γ} {s t s' t' : Term C}
    (e : homogeneousPath C s t ≅ homogeneousPath C s' t')
    (h : ∀ x p, (e.hom.app x p).val = p.val)
    (x : Γ.Elements) (p : (homogeneousPath C s' t').obj x) :
    (e.inv.app x p).val = p.val := by
  have hp := h x (e.inv.app x p)
  rw [e.inv_hom_id_app_apply] at hp
  exact hp.symm

variable (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
theorem field_path_element
    (x : (total (liftedDecode a)).Elements) (p : (identityFieldPath .carrier a s).obj x) :
    ((identityFieldPathIso .carrier a s).hom.app x p).val = p.val := by
  unfold identityFieldPathIso
  exact endpoint_element (by rfl) (by rfl) x p

noncomputable def rawElement (x : (total (liftedDecode a)).Elements)
    (p : (reindex (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)).obj x) :=
  (preservesReindexIso .carrier
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).1)
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).2.selectedInverse)
    (sourceStructure .carrier a s) (targetStructure .carrier a) (identityFieldBase .carrier a)).hom.app x p

theorem witness_element (x : (total (liftedDecode a)).Elements)
    (p : (reindex (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)).obj x) :
    ((identityWitnessIso .carrier a s).hom.app x p).val = (rawElement a s x p).val := by
  unfold identityWitnessIso
  exact carrier_cast_element
    (congrArg (fun f => Functor.whiskerLeft
      (projection (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))).mapElements f)
      (carrierEquivalence_map_at a))
    (congrArg (fun f => Functor.whiskerLeft
      (projection (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))).mapElements f)
      (carrierEquivalence_inverse_at a)) _ _ x (rawElement a s x p)

theorem seed_element (x : (total (liftedDecode a)).Elements)
    (p : (reindex (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)).obj x) :
    ((RecoveryActualPreservation.seedIso a s).hom.app x p).val = (rawElement a s x p).val :=
  (inverse_element (identityFieldPathIso .carrier a s) (field_path_element a s)
    x ((identityWitnessIso .carrier a s).hom.app x p)).trans (witness_element a s x p)
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedPointwise

section SourceSeedChart
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}}
theorem reindex_cast_element (C : Family Γ) (s t : Term C)
    (σ τ : Δ ⟶ Γ) (h : σ = τ) (x : Δ.Elements)
    (p : (reindex (homogeneousPath C s t) σ).obj x) :
    HEq (((homogeneousReindexIso C s t τ).hom.app x
      ((eqToIso (congrArg (reindex (homogeneousPath C s t)) h)).hom.app x p)).val)
      (((homogeneousReindexIso C s t σ).hom.app x p).val) := by
  cases h
  rfl

theorem chart_comparison_element {C P Q : Family Γ} {s t s' t' : Term C}
    (i : P ≅ homogeneousPath C s t) (j : Q ≅ homogeneousPath C s' t')
    (hs : s = s') (ht : t = t') (σ : Δ ⟶ Γ) (x : Δ.Elements)
    (p : P.obj (σ.mapElements.obj x)) :
    ((homogeneousReindexIso C s' t' σ).hom.app x
      (j.hom.app (σ.mapElements.obj x)
        ((i ≪≫ eqToIso (congrArg₂ (homogeneousPath C) hs ht) ≪≫ j.symm).hom.app
          (σ.mapElements.obj x) p))).val =
    ((homogeneousReindexIso C s t σ).hom.app x (i.hom.app (σ.mapElements.obj x) p)).val := by
  cases hs
  cases ht
  change ((homogeneousReindexIso C s t σ).hom.app x
    (j.hom.app _ (j.inv.app _ (i.hom.app _ p)))).val = _
  rw [j.inv_hom_id_app_apply]
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedChart

section SourceSeedChartActual
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}}
theorem chart_comparison_actual {C P Q : Family Γ} {s t s' t' : Term C}
    (i : P ≅ homogeneousPath C s t) (j : Q ≅ homogeneousPath C s' t')
    (hs : s = s') (ht : t = t') (c : P ≅ Q)
    (hc : c = i ≪≫ eqToIso (congrArg₂ (homogeneousPath C) hs ht) ≪≫ j.symm)
    (σ : Δ ⟶ Γ) (x : Δ.Elements) (p : P.obj (σ.mapElements.obj x)) :
    ((homogeneousReindexIso C s' t' σ).hom.app x
      (j.hom.app (σ.mapElements.obj x) (c.hom.app (σ.mapElements.obj x) p))).val =
    ((homogeneousReindexIso C s t σ).hom.app x (i.hom.app (σ.mapElements.obj x) p)).val := by
  cases hc
  exact chart_comparison_element i j hs ht σ x p
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedChartActual

section SourceSeedLegs
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ Ξ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def rawAlong (τ : Ξ ⟶ total (targetData .carrier a)) :=
  preservesReindexIso .carrier
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).1)
    (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements (carrierEquivalence a).2.selectedInverse)
    (sourceStructure .carrier a s) (targetStructure .carrier a) τ
variable (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def castElement (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  reindex_cast_element
    (liftedDecode (targetCode .carrier (σ ≫ a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
    (targetStructure .carrier (σ ≫ a))
    (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)
    (identityFieldBase .carrier (σ ≫ a)) (new_point_fields a σ) x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def chartElement (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  chart_comparison_actual
    (rawAlong a s (RecoveryPointedFields.oldFields a σ))
    (rawAlong (σ ≫ a) (s.reindex σ) (RecoveryPointedFields.newFields a σ))
    (RecoveryPointedFields.mappedSource_eq a σ s) (RecoveryPointedFields.target_eq a σ)
    (RecoveryPointedFields.preservationIso a σ s) rfl
    (pointFields a σ) x p
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedLegs

section SourceSeedCompose
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ Ξ : Context.{u+1}}
theorem composition_element (C : Family Γ) (s t : Term C) (σ : Δ ⟶ Γ) (τ : Ξ ⟶ Δ)
    (x : Ξ.Elements) (p : (reindex (homogeneousPath C s t) (τ ≫ σ)).obj x) :
    ((homogeneousReindexIso C s t (τ ≫ σ)).hom.app x p).val =
    ((homogeneousReindexIso (reindex C σ) (s.reindex σ) (t.reindex σ) τ).hom.app x
      ((homogeneousReindexIso C s t σ).hom.app (τ.mapElements.obj x) p)).val := rfl
variable (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def composeElement (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  composition_element
    (liftedDecode (targetCode .carrier (σ ≫ a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
    (targetStructure .carrier (σ ≫ a))
    (RecoveryPointedFields.newFields a σ) (pointFields a σ) x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def oldComposeElement (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  composition_element
    (liftedDecode (targetCode .carrier a))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s))
    (targetStructure .carrier a)
    (RecoveryPointedFields.oldFields a σ) (pointFields a σ) x p
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedCompose

section SourceSeedActual
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ Ξ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
variable (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def castActual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  reindex_cast_element
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
    (targetStructure .carrier (σ ≫ a))
    (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)
    (identityFieldBase .carrier (σ ≫ a)) (new_point_fields a σ) x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def chartActual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  chart_comparison_actual
    (rawAlong a s (RecoveryPointedFields.oldFields a σ))
    (rawAlong (σ ≫ a) (s.reindex σ) (RecoveryPointedFields.newFields a σ))
    (RecoveryPointedFields.mappedSource_eq a σ s) (RecoveryPointedFields.target_eq a σ)
    (RecoveryPointedFields.preservationIso a σ s) rfl
    (pointFields a σ) x p
set_option linter.defProp false in
noncomputable def composeActual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  composition_element
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
    (targetStructure .carrier (σ ≫ a))
    (RecoveryPointedFields.newFields a σ) (pointFields a σ) x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def oldComposeActual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  composition_element
    (reindex (targetCarrier a) (projection (targetData .carrier a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s))
    (targetStructure .carrier a)
    (RecoveryPointedFields.oldFields a σ) (pointFields a σ) x p
set_option linter.defProp false in
noncomputable def preservationActual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (castActual a s σ x p).trans (heq_of_eq
    ((composeActual a s σ x p).trans ((chartActual a s σ x p).trans
      (oldComposeActual a s σ x p).symm)))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedActual

section SourceSeedOuterLegs
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedLeft (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=

  congrArg (fun z => (piReindex _ _ (liftSub (liftedDecode a) σ)).app x z)
    (seed_element a s ((liftSub (liftedDecode a) σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def seedRight (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=

  seed_element (σ ≫ a) (s.reindex σ) x ((eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)))
      (new_point_fields a σ))).hom.app x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedOuterLegs

section SourceSeedRaw
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
theorem rawElement_actual (x : (total (liftedDecode a)).Elements)
    (p : (reindex (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)).obj x) :
    (rawElement a s x p).val =
    ((homogeneousReindexIso (reindex (targetCarrier a) (projection (targetData .carrier a)))
      (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
        (carrierEquivalence a).1) (sourceStructure .carrier a s))
      (targetStructure .carrier a) (identityFieldBase .carrier a)).hom.app x p).val := rfl

end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedRaw

section SourceSeedAlignment
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ Ξ : Context.{u+1}}
theorem reindex_eq_element (C : Family Γ) (s t : Term C) (σ τ : Δ ⟶ Γ) (h : σ = τ)
    (x : Δ.Elements) (p : (reindex (homogeneousPath C s t) σ).obj x)
    (q : (reindex (homogeneousPath C s t) τ).obj x) (hp : HEq p q) :
    HEq (((homogeneousReindexIso C s t σ).hom.app x p).val)
      (((homogeneousReindexIso C s t τ).hom.app x q).val) := by
  cases h
  cases eq_of_heq hp
  rfl
variable (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedLeftNormalized (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (seedLeft a s σ x p).trans
    ((congrArg (fun z => (piReindex _ _ (liftSub (liftedDecode a) σ)).app x z)
      (rawElement_actual a s ((liftSub (liftedDecode a) σ).mapElements.obj x) p)).trans
      (composition_element
        (reindex (targetCarrier a) (projection (targetData .carrier a)))
        (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
          (carrierEquivalence a).1) (sourceStructure .carrier a s))
        (targetStructure .carrier a) (identityFieldBase .carrier a) (liftSub (liftedDecode a) σ) x p).symm)
set_option linter.defProp false in
noncomputable def seedRightNormalized (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (seedRight a s σ x p).trans
    (rawElement_actual (σ ≫ a) (s.reindex σ) x
      ((eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)))
        (new_point_fields a σ))).hom.app x
        ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)))
set_option linter.defProp false in
noncomputable def oldRawAlignment (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  reindex_eq_element
    (reindex (targetCarrier a) (projection (targetData .carrier a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s))
    (targetStructure .carrier a) (pointFields a σ ≫ RecoveryPointedFields.oldFields a σ)
    (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a) (old_point_fields a σ) x p p HEq.rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedAlignment

section SourceSeedChosenCast
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}}
theorem reindex_cast_actual (C : Family Γ) (s t : Term C)
    (σ τ : Δ ⟶ Γ) (h : σ = τ)
    (c : reindex (homogeneousPath C s t) σ ≅ reindex (homogeneousPath C s t) τ)
    (hc : c = eqToIso (congrArg (reindex (homogeneousPath C s t)) h))
    (x : Δ.Elements) (p : (reindex (homogeneousPath C s t) σ).obj x) :
    HEq (((homogeneousReindexIso C s t τ).hom.app x (c.hom.app x p)).val)
      (((homogeneousReindexIso C s t σ).hom.app x p).val) := by
  cases hc
  exact reindex_cast_element C s t σ τ h x p
variable (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def castChosenActual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  reindex_cast_actual
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
    (targetStructure .carrier (σ ≫ a))
    (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)
    (identityFieldBase .carrier (σ ≫ a)) (new_point_fields a σ)
    (eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)))
      (new_point_fields a σ))) rfl x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def preservationChosenActual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (castChosenActual a s σ x p).trans (heq_of_eq
    ((composeActual a s σ x p).trans ((chartActual a s σ x p).trans
      (oldComposeActual a s σ x p).symm)))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedChosenCast

section SourceSeedContextual
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ Ξ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
variable (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def castContextual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  reindex_cast_actual (Δ := (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))))
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
    (targetStructure .carrier (σ ≫ a))
    (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)
    (identityFieldBase .carrier (σ ≫ a)) (new_point_fields a σ)
    (eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)))
      (new_point_fields a σ))) rfl x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def chartContextual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  chart_comparison_actual (Δ := (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))))
    (rawAlong a s (RecoveryPointedFields.oldFields a σ))
    (rawAlong (σ ≫ a) (s.reindex σ) (RecoveryPointedFields.newFields a σ))
    (RecoveryPointedFields.mappedSource_eq a σ s) (RecoveryPointedFields.target_eq a σ)
    (RecoveryPointedFields.preservationIso a σ s) rfl
    (pointFields a σ) x p
set_option linter.defProp false in
noncomputable def composeContextual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  composition_element (Ξ := (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))))
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
    (targetStructure .carrier (σ ≫ a))
    (RecoveryPointedFields.newFields a σ) (pointFields a σ) x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def oldComposeContextual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  composition_element (Ξ := (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))))
    (reindex (targetCarrier a) (projection (targetData .carrier a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s))
    (targetStructure .carrier a)
    (RecoveryPointedFields.oldFields a σ) (pointFields a σ) x p
set_option linter.defProp false in
noncomputable def preservationContextual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (castContextual a s σ x p).trans (heq_of_eq
    ((composeContextual a s σ x p).trans ((chartContextual a s σ x p).trans
      (oldComposeContextual a s σ x p).symm)))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedContextual

section SourceSeedHetero
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
theorem seed_raw_hetero (x : (total (liftedDecode a)).Elements)
    (p : (reindex (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)).obj x) :
    HEq (((RecoveryActualPreservation.seedIso a s).hom.app x p).val)
    (((homogeneousReindexIso (reindex (targetCarrier a) (projection (targetData .carrier a)))
      (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
        (carrierEquivalence a).1) (sourceStructure .carrier a s))
      (targetStructure .carrier a) (identityFieldBase .carrier a)).hom.app x p).val) :=
  heq_of_eq ((seed_element a s x p).trans (rawElement_actual a s x p))
variable (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedRightHetero (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  seed_raw_hetero (σ ≫ a) (s.reindex σ) x
    ((eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)))
      (new_point_fields a σ))).hom.app x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedHetero

section SourceSeedPointCast
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ Ξ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
variable (σ : Δ ⟶ Γ)
noncomputable def pointCast :
    (show Family (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))) from
      reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))
        (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)) ≅
    reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (identityFieldBase .carrier (σ ≫ a)) :=
  eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ))) (new_point_fields a σ))
set_option linter.defProp false in
noncomputable def castPoint (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  reindex_cast_actual (Δ := (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))))
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
    (targetStructure .carrier (σ ≫ a))
    (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)
    (identityFieldBase .carrier (σ ≫ a)) (new_point_fields a σ)
    (pointCast a s σ) rfl x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def preservationPoint (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (castPoint a s σ x p).trans (heq_of_eq
    ((composeContextual a s σ x p).trans ((chartContextual a s σ x p).trans
      (oldComposeContextual a s σ x p).symm)))
set_option linter.defProp false in
noncomputable def seedRightPoint (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  seed_raw_hetero (σ ≫ a) (s.reindex σ) x
    ((pointCast a s σ).hom.app x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedPointCast

section SourceSeedCanonicalHom
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedRightCanonical (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  seed_raw_hetero (σ ≫ a) (s.reindex σ) x
    ((@Iso.hom (Family (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))) _
      (reindex (homogeneousPath
        (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
        (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
          (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
        (targetStructure .carrier (σ ≫ a))) (pointFields a σ ≫ RecoveryPointedFields.newFields a σ))
      (reindex (homogeneousPath
        (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
        (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
          (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
        (targetStructure .carrier (σ ≫ a))) (identityFieldBase .carrier (σ ≫ a)))
      (pointCast a s σ)).app x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedCanonicalHom
