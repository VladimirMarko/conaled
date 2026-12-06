import Examples.RestrictedGroupNerveNaturality.Cartesian.SuppliedWholeChart

/- RelationObservationData -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (s : Term (liftedDecode a)) (t : Term (liftedDecode b))
  (w : Term (equivalences .carrier s t))
noncomputable def inverseWitness := Term.map (relationAtIso .carrier a b s t).inv w
noncomputable def inverseIndex := pair (A := relation .carrier a s)
  (pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier b t)) (inverseWitness a b s t w)
noncomputable def relationValue {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  ((Term.reindex (Reordered.witness .carrier a s) (inverseIndex a b s t w)).val x).val.val
    ((inverseIndex a b s t w ≫ Reordered.dataIndex .carrier a s).mapElements.map h) r
noncomputable def recordValue {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  (w.val x).2.val.val (extendHom (equiv (liftedDecode a) (liftedDecode b)) h (w.val x).1) r
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- PreservationPairObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies StructureIdentity.Native
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ}
  (e₀ e₁ : Σ f : A ⟶ B, HomotopyEquivalence f) (g₀ g₁ : B ⟶ A)
  (s₀ s₁ : Term A) (t₀ t₁ : Term B)
  (he : e₀ = e₁) (hi₀ : e₀.2.selectedInverse = g₀) (hi₁ : e₁.2.selectedInverse = g₁)
  (hs : s₀ = s₁) (ht : t₀ = t₁)
noncomputable def carrierPairIso :
    preserves .carrier e₀.1 g₀ s₀ t₀ ≅ preserves .carrier e₁.1 g₁ s₁ t₁ :=
  eqToIso ((congrArg (fun g => preserves .carrier e₀.1 g s₀ t₀) hi₀.symm).trans
    ((congrArg₂ (preserves .carrier e₀.1 e₀.2.selectedInverse) hs ht).trans
      ((congrArg (fun e : Σ f : A ⟶ B, HomotopyEquivalence f =>
        preserves .carrier e.1 e.2.selectedInverse s₁ t₁) he).trans
        (congrArg (fun g => preserves .carrier e₁.1 g s₁ t₁) hi₁))))
theorem carrier_pair_inverse_value {x y : Γ.Elements}
    (q : (preserves .carrier e₁.1 g₁ s₁ t₁).obj x)
    (h : x ⟶ y) (r : (interval Γ).obj y) :
    (((carrierPairIso e₀ e₁ g₀ g₁ s₀ s₁ t₀ t₁ he hi₀ hi₁ hs ht).inv.app x q).val.val h r) =
      q.val.val h r := by
  cases he
  cases hs
  cases ht
  rfl
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- RelationPathReindexObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} (B : Family Γ) (s t : Term B) (σ : Δ ⟶ Γ)
theorem reindex_inverse_value {x y : Δ.Elements}
    (q : (homogeneousPath (reindex B σ) (Term.reindex s σ) (Term.reindex t σ)).obj x)
    (h : x ⟶ y) (r : (interval Δ).obj y) :
    (((homogeneousReindexIso B s t σ).inv.app x q).val.val (σ.mapElements.map h) r) =
      q.val.val h r :=
  piInverseValue_map (A := interval Γ) (B := reindex B (projection (interval Γ))) σ q.val h r
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- RelationFieldData -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (s : Term (liftedDecode a)) (t : Term (liftedDecode b))
  (w : Term (equivalences .carrier s t))
noncomputable def endpointIndex := pair (A := objects .carrier Γ) (𝟙 Γ) (objectOf .carrier b t)
noncomputable def carrierRelation := Exchange.witnesses (NativeUnivalence.basedEquivalences a) (objectFields .carrier)
noncomputable def endpointCarriers := reindex (carrierRelation a) (endpointIndex b t)
noncomputable def relationFieldIndex :=
  liftSub (carrierRelation a) (endpointIndex b t) ≫
    Exchange.swap (NativeUnivalence.basedEquivalences a) (objectFields .carrier) ≫
    PiDomain.baseMap (targetDataIso .carrier a).hom
noncomputable def reindexedRelationWitness :=
  Term.map (eqToIso (sigma_reindex (carrierRelation a)
    (reindex (exchangedWitnesses .carrier a s)
      (Exchange.swap (NativeUnivalence.basedEquivalences a) (objectFields .carrier)))
    (endpointIndex b t))).hom (inverseWitness a b s t w)
noncomputable def carrierFieldSection : Γ ⟶ total (endpointCarriers a b t) :=
  pair (𝟙 Γ) (sigmaFst (reindexedRelationWitness a b s t w))
noncomputable def fieldArrow {x y : Γ.Elements} (h : x ⟶ y) :=
  (carrierFieldSection a b s t w).mapElements.map h
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- DecodedMapObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies StructureIdentity.Native
universe u
theorem decoded_reindex_map {Γ Δ Θ : Context.{u+1}} (A B : Family Γ)
    (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) (s : Term (reindex (equiv A B) σ)) :
    ((equivReindexSections A B (τ ≫ σ)).symm (Term.reindex s τ)).1 =
      Functor.whiskerLeft τ.mapElements ((equivReindexSections A B σ).symm s).1 :=
  congrArg Sigma.fst (equivReindexSections_symm_reindex A B σ τ s)
theorem decoded_hom_map {Γ Δ Θ : Context.{u+1}} (A B : Family Γ)
    (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) (s : Term (reindex (equiv A B) (τ ≫ σ))) :
    ((equivReindexSections (reindex A σ) (reindex B σ) τ).symm
      (Term.map (Functor.whiskerLeft τ.mapElements (equivReindexIso A B σ).hom) s)).1 =
      ((equivReindexSections A B (τ ≫ σ)).symm s).1 := by
  have h := congrArg (equivReindexSections (reindex A σ) (reindex B σ) τ).symm
    (equivReindexIso_hom_reindex_sections A B σ τ s)
  exact congrArg Sigma.fst (h.trans (Equiv.symm_apply_apply _ _))
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- RelationMapComparisonSplit -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP
universe u
variable {Γ : Context.{u+1}} (D : SquareKit.StructureIdentity.Description.{u})
  (a b : Γ ⟶ smallFamilyCodes.{u})
  (t : Term (family D (liftedDecode b)))
theorem relation_map_at :
  let τ := pair (A := objects D Γ) (𝟙 Γ) (objectOf D b t)
  let E := Exchange.witnesses (SmallUniverse.NativeUnivalence.basedEquivalences a) (objectFields D)
  let A := SmallUniverse.liftedDecode (SmallUniverse.NativeUnivalence.movingSource a)
  let B := SmallUniverse.liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ))
  let σ := pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term b)
  let i : reindex E τ ≅ EquivalenceFamilies.equiv (SmallUniverse.liftedDecode a) (SmallUniverse.liftedDecode b) :=
    EquivalenceFamilies.equivReindexIso A B σ
  let ρ := liftSub E τ ≫
    Exchange.swap (SmallUniverse.NativeUnivalence.basedEquivalences a) (objectFields D) ≫
    PiDomain.baseMap (targetDataIso D a).hom
  let π := projection (targetData D a)
  let e := carrierEquivalence a
  let π₀ := projection (reindex E τ)
  let κ := PiDomain.baseMap i.hom
  let e' := genericEquivalence (SmallUniverse.liftedDecode a) (SmallUniverse.liftedDecode b)
  let E₀ : Σ f : reindex (SmallUniverse.liftedDecode a) π₀ ⟶
      reindex (SmallUniverse.liftedDecode b) π₀, HomotopyEquivalence f :=
    ⟨Functor.whiskerLeft (ρ ≫ π).mapElements e.1, e.2.reindex (ρ ≫ π)⟩
  let E₁ : Σ f : reindex (SmallUniverse.liftedDecode a) π₀ ⟶
      reindex (SmallUniverse.liftedDecode b) π₀, HomotopyEquivalence f :=
    ⟨Functor.whiskerLeft κ.mapElements e'.1, e'.2.reindex κ⟩
  E₀.1 = E₁.1 := by
  let τ := pair (A := objects D Γ) (𝟙 Γ) (objectOf D b t)
  let E := Exchange.witnesses (SmallUniverse.NativeUnivalence.basedEquivalences a) (objectFields D)
  let A := SmallUniverse.liftedDecode (SmallUniverse.NativeUnivalence.movingSource a)
  let B := SmallUniverse.liftedDecode (SmallUniverse.NativeUnivalence.movingTarget (Γ := Γ))
  let σ := pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term b)
  let i : reindex E τ ≅ EquivalenceFamilies.equiv (SmallUniverse.liftedDecode a) (SmallUniverse.liftedDecode b) :=
    EquivalenceFamilies.equivReindexIso A B σ
  let ρ := liftSub E τ ≫
    Exchange.swap (SmallUniverse.NativeUnivalence.basedEquivalences a) (objectFields D) ≫
    PiDomain.baseMap (targetDataIso D a).hom
  let π := projection (targetData D a)
  let e := carrierEquivalence a
  let π₀ := projection (reindex E τ)
  let C' := EquivalenceFamilies.equiv (SmallUniverse.liftedDecode a) (SmallUniverse.liftedDecode b)
  let π' := projection C'
  let κ := PiDomain.baseMap i.hom
  let e' := genericEquivalence (SmallUniverse.liftedDecode a) (SmallUniverse.liftedDecode b)
  let E₀ : Σ f : reindex (SmallUniverse.liftedDecode a) π₀ ⟶
      reindex (SmallUniverse.liftedDecode b) π₀, HomotopyEquivalence f :=
    ⟨Functor.whiskerLeft (ρ ≫ π).mapElements e.1, e.2.reindex (ρ ≫ π)⟩
  let E₁ : Σ f : reindex (SmallUniverse.liftedDecode a) π₀ ⟶
      reindex (SmallUniverse.liftedDecode b) π₀, HomotopyEquivalence f :=
    ⟨Functor.whiskerLeft κ.mapElements e'.1, e'.2.reindex κ⟩
  have h₀ : ((EquivalenceFamilies.equivReindexSections A B (π₀ ≫ σ)).symm
      (generic (reindex E τ))).1 = E₀.1 :=
    decoded_reindex_map A B (carrierProjection a) (ρ ≫ π)
      (Term.reindex (generic (EquivalenceFamilies.equiv A B)) (unpackCarriers a))
  have h₁ : ((EquivalenceFamilies.equivReindexSections (reindex A σ) (reindex B σ) π₀).symm
      (Term.map (Functor.whiskerLeft π₀.mapElements i.hom) (generic (reindex E τ)))).1 = E₁.1 :=
    decoded_reindex_map (reindex A σ) (reindex B σ) π' κ (generic C')
  have h := decoded_hom_map A B σ π₀ (generic (reindex E τ))
  exact h₀.symm.trans (h.symm.trans h₁)

end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- RelationEndpointsChecked -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (s : Term (liftedDecode a)) (t : Term (liftedDecode b))
noncomputable def endpointEquivIso := equivReindexIso
  (liftedDecode (NativeUnivalence.movingSource a)) (liftedDecode (NativeUnivalence.movingTarget (Γ := Γ)))
  (pair (A := SmallUniverse.family Γ) (𝟙 Γ) (SmallUniverse.term b))
noncomputable def endpointEquivBase := PiDomain.baseMap (endpointEquivIso a b).hom
noncomputable def oldSource := Term.map
  (Functor.whiskerLeft (relationFieldIndex a b t ≫ projection (targetData .carrier a)).mapElements
    (carrierEquivalence a).1)
  (reindexTerm .carrier (sourceStructure .carrier a s) (relationFieldIndex a b t))
noncomputable def newSource := Term.map
  (Functor.whiskerLeft (endpointEquivBase a b).mapElements
    (genericEquivalence (liftedDecode a) (liftedDecode b)).1)
  (reindexTerm .carrier (reindexTerm .carrier s (projection (equiv (liftedDecode a) (liftedDecode b))))
    (endpointEquivBase a b))
noncomputable def oldTarget := reindexTerm .carrier (targetStructure .carrier a) (relationFieldIndex a b t)
noncomputable def newTarget := reindexTerm .carrier
  (reindexTerm .carrier t (projection (equiv (liftedDecode a) (liftedDecode b)))) (endpointEquivBase a b)
theorem source_endpoint : oldSource a b s t = newSource a b s := by
  unfold oldSource newSource
  apply congrArg₂ (fun f z => Term.map f z)
  · exact relation_map_at .carrier a b t
  · apply Term.ext
    intro x
    rfl
theorem target_endpoint : oldTarget a b t = newTarget a b t := by
  apply Term.ext
  intro x
  rfl
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- EndpointInverseObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} (B : Family Γ) {a b c d : Term B}
theorem endpoint_inverse_value (ha : a = c) (hb : b = d)
    {x y : Γ.Elements} (q : (homogeneousPath B c d).obj x)
    (h : x ⟶ y) (r : (interval Γ).obj y) :
    (((eqToIso (congrArg₂ (homogeneousPath B) ha hb)).inv.app x q).val.val h r) =
      q.val.val h r := by
  cases ha
  cases hb
  rfl
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- IndexInverseObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} (B : Family Γ) (s t : Term B)
theorem index_inverse_value (σ τ : Δ ⟶ Γ) (e : σ = τ)
    {x y : Δ.Elements} (q : (reindex (homogeneousPath B s t) τ).obj x)
    (h : x ⟶ y) (r : (interval Δ).obj y) :
    HEq ((((eqToIso (congrArg (reindex (homogeneousPath B s t)) e)).inv.app x q).val.val
      (σ.mapElements.map h) r)) (q.val.val (τ.mapElements.map h) r) := by
  cases e
  rfl
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- DomainRecordData -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (s : Term (liftedDecode a)) (t : Term (liftedDecode b))
  (w : Term (equivalences .carrier s t))
noncomputable def domainRecord (x : Γ.Elements) :=
  (PiDomain.sigmaCongr (endpointEquivIso a b) (equivalenceFields .carrier s t)).inv.app x (w.val x)
noncomputable def domainValue {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  (domainRecord a b s t w x).2.val.val
    ((endpointEquivBase a b).mapElements.map (fieldArrow a b s t w h)) r
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- RelationToDomain -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (s : Term (liftedDecode a)) (t : Term (liftedDecode b))
  (w : Term (equivalences .carrier s t))
theorem relation_to_domain_value {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    relationValue a b s t w h r = domainValue a b s t w h r := by
  refine (reindex_inverse_value
    (reindex (targetCarrier a) (projection (targetData .carrier a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s))
    (targetStructure .carrier a)
    (relationFieldIndex a b t) _ (fieldArrow a b s t w h) r).trans ?_
  refine (endpoint_inverse_value _ (source_endpoint a b s t) (target_endpoint a b t) _ _ _).trans ?_
  rfl
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- SigmaDomainObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (R : Family Γ) (i : A ≅ B)
  (s t : Term (reindex R (projection B)))
  (w : Term (sigma B (homogeneousPath (reindex R (projection B)) s t)))
noncomputable def changedRecord := Term.map
  (PiDomain.sigmaCongr i (homogeneousPath (reindex R (projection B)) s t)).inv w
noncomputable def changedValue {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  ((changedRecord R i s t w).val x).2.val.val
    ((pair (𝟙 Γ) (sigmaFst (changedRecord R i s t w)) ≫ PiDomain.baseMap i.hom).mapElements.map h) r
noncomputable def originalValue {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  (w.val x).2.val.val ((pair (𝟙 Γ) (sigmaFst w)).mapElements.map h) r
theorem sigma_domain_value {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    HEq (changedValue R i s t w h r) (originalValue R s t w h r) := by
  exact index_inverse_value (reindex R (projection B)) s t
    (PiDomain.baseMap i.inv ≫ PiDomain.baseMap i.hom) (𝟙 (total B))
    (PiDomain.baseMap_inv_hom i) (w.val x).2
    ((pair (𝟙 Γ) (sigmaFst w)).mapElements.map h) r
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- SigmaDomainExtended -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (R : Family Γ) (i : A ≅ B)
  (s t : Term (reindex R (projection B)))
  (w : Term (sigma B (homogeneousPath (reindex R (projection B)) s t)))
theorem original_extended_value {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    originalValue R s t w h r = (w.val x).2.val.val (extendHom B h (w.val x).1) r :=
  (Homotopy.homogeneous_eval_extend (A := B) (B := R) h _ _
    ((sigmaFst w).property h) (w.val x).2.val r).symm
set_option linter.defProp false in
noncomputable def sigma_domain_extended_value {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :=
  (sigma_domain_value R i s t w h r).trans (heq_of_eq (original_extended_value R s t w h r))
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- DomainToRecord -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (s : Term (liftedDecode a)) (t : Term (liftedDecode b))
  (w : Term (equivalences .carrier s t))
theorem domain_to_record_value {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    HEq (domainValue a b s t w h r) (recordValue a b s t w h r) := by
  exact sigma_domain_extended_value (liftedDecode b) (endpointEquivIso a b)
    (Term.map (genericEquivalence (liftedDecode a) (liftedDecode b)).1
      (Term.reindex s (projection (equiv (liftedDecode a) (liftedDecode b)))))
    (Term.reindex t (projection (equiv (liftedDecode a) (liftedDecode b)))) w h r
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end

/- RelationWitnessObservation -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryRelationObservation
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a b : Γ ⟶ smallFamilyCodes.{u})
  (s : Term (liftedDecode a)) (t : Term (liftedDecode b))
  (w : Term (equivalences .carrier s t))
theorem relation_witness_value {x y : Γ.Elements} (h : x ⟶ y) (r : (interval Γ).obj y) :
    HEq (relationValue a b s t w h r) (recordValue a b s t w h r) :=
  (heq_of_eq (relation_to_domain_value a b s t w h r)).trans
    (domain_to_record_value a b s t w h r)
end SquareKit.Cubical.Cartesian.RecoveryRelationObservation
end
