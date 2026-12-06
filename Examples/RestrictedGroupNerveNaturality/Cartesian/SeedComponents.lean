import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedCharts

/- SourceSeedOuterLegs -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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

  seed_element (σ ≫ a) (Term.reindex s σ) x ((eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)))
      (new_point_fields a σ))).hom.app x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedRaw -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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

end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedHetero -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
  seed_raw_hetero (σ ≫ a) (Term.reindex s σ) x
    ((eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)))
      (new_point_fields a σ))).hom.app x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedPointCast -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ Ξ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
variable (σ : Δ ⟶ Γ)
noncomputable def pointCast :
    (show Family (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))) from
      reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))
        (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)) ≅
    reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a)) :=
  eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ))) (new_point_fields a σ))
set_option linter.defProp false in
noncomputable def castPoint (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  reindex_cast_actual (Δ := (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))))
    (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
      (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)))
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
  seed_raw_hetero (σ ≫ a) (Term.reindex s σ) x
    ((pointCast a s σ).hom.app x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedCanonicalHom -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedRightCanonical (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  seed_raw_hetero (σ ≫ a) (Term.reindex s σ) x
    ((@Iso.hom (Family (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))) _
      (reindex (homogeneousPath
        (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
        (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
          (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)))
        (targetStructure .carrier (σ ≫ a))) (pointFields a σ ≫ RecoveryPointedFields.newFields a σ))
      (reindex (homogeneousPath
        (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
        (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
          (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)))
        (targetStructure .carrier (σ ≫ a))) (identityFieldBase .carrier (σ ≫ a)))
      (pointCast a s σ)).app x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SeedCastComposition -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
set_option linter.defProp false in
noncomputable def seedRawThroughCast
    (ρ : total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))) ⟶ total (targetData .carrier a))
    (e : ρ = identityFieldBase .carrier a)
    (c : reindex (preservationWitnesses .carrier a s) ρ ≅
      reindex (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
    (hc : c = eqToIso (congrArg (reindex (preservationWitnesses .carrier a s)) e))
    (x : (total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s) ρ).obj x) :=
  (seed_raw_hetero a s x (c.hom.app x p)).trans
    (reindex_cast_actual
      (reindex (targetCarrier a) (projection (targetData .carrier a)))
      (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
        (carrierEquivalence a).1) (sourceStructure .carrier a s))
      (targetStructure .carrier a) ρ (identityFieldBase .carrier a) e c hc x p)
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SeedCastPoint -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedThroughPoint (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  seedRawThroughCast (σ ≫ a) (Term.reindex s σ)
    (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)
    (new_point_fields a σ) (pointCast a s σ) rfl x
    ((RecoveryPointedFields.preservationIso a σ s).hom.app ((pointFields a σ).mapElements.obj x) p)
set_option linter.defProp false in
noncomputable def seedRightCombined (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (seedThroughPoint a s σ x p).trans (heq_of_eq
    ((composeContextual a s σ x p).trans ((chartContextual a s σ x p).trans
      (oldComposeContextual a s σ x p).symm)))
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedAlignment -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
    (rawElement_actual (σ ≫ a) (Term.reindex s σ) x
      ((eqToIso (congrArg (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)))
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
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedSides -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedLeftSide (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (heq_of_eq (seedLeftNormalized a s σ x p)).trans (oldRawAlignment a s σ x p).symm
set_option linter.defProp false in
noncomputable def seedRightSide (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  seedRightCombined a s σ x p
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedContextBridge -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Ω Γ Δ : Context.{u+1}}
theorem context_reindex_element (h : Γ = Δ) (C : Family Ω) (s t : Term C)
    (σ : Γ ⟶ Ω) (τ : Δ ⟶ Ω) (hs : HEq σ τ)
    (x : Γ.Elements) (y : Δ.Elements) (hx : HEq x y)
    (p : (reindex (homogeneousPath C s t) σ).obj x)
    (q : (reindex (homogeneousPath C s t) τ).obj y) (hp : HEq p q) :
    HEq (((homogeneousReindexIso C s t σ).hom.app x p).val)
      (((homogeneousReindexIso C s t τ).hom.app y q).val) := by
  cases h
  cases eq_of_heq hs
  cases eq_of_heq hx
  cases eq_of_heq hp
  rfl
variable (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def rawContextBridge (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  context_reindex_element
    (Γ := total (reindex (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
      (pair (𝟙 Δ) ((Term.reindex (carrierPoint a)) σ))))
    (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))
    rfl (reindex (targetCarrier a) (projection (targetData .carrier a)))
    (Term.map (Functor.whiskerLeft (projection (targetData .carrier a)).mapElements
      (carrierEquivalence a).1) (sourceStructure .carrier a s)) (targetStructure .carrier a)
    (pointFields a σ ≫ RecoveryPointedFields.oldFields a σ)
    (pointFields a σ ≫ RecoveryPointedFields.oldFields a σ) HEq.rfl x x HEq.rfl p p HEq.rfl
set_option linter.defProp false in
noncomputable def seedLeftContextual (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (seedLeftSide a s σ x p).trans (rawContextBridge a s σ x p)
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedSquareDirect -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedJoined (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (seedLeftContextual a s σ x p).trans (seedRightSide a s σ x p).symm

end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedComparisonMaps -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def canonicalPointHom :=
  @Iso.hom (Family (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))) _
      (reindex (homogeneousPath
        (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
        (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
          (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)))
        (targetStructure .carrier (σ ≫ a))) (pointFields a σ ≫ RecoveryPointedFields.newFields a σ))
      (reindex (homogeneousPath
        (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
        (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
          (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (Term.reindex s σ)))
        (targetStructure .carrier (σ ≫ a))) (identityFieldBase .carrier (σ ≫ a)))
      (pointCast a s σ)

theorem pointCast_hom_canonical : (pointCast a s σ).hom = canonicalPointHom a s σ := rfl

theorem preservationAtPoint_hom_canonical :
    (preservationAtPoint a s σ).hom =
      Functor.whiskerLeft (pointFields a σ).mapElements (RecoveryPointedFields.preservationIso a σ s).hom ≫
        canonicalPointHom a s σ := rfl
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedFieldPathElement -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem fieldPath_element (x : (total (liftedDecode (σ ≫ a))).Elements)
    (q : (reindex (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ)).obj x) :
    HEq (((fieldPathComparison a s σ).hom.app x q).val)
      ((piReindex _ _ (liftSub (liftedDecode a) σ)).app x q.val) := HEq.rfl
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedMappedBody -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedMappedBody (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (fieldPath_element a s σ x
    ((RecoveryActualPreservation.seedIso a s).hom.app ((liftSub (liftedDecode a) σ).mapElements.obj x) p)).trans
      (seedJoined a s σ x p)
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSeedMappedElementTyped -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem eq_of_observation {α β : Sort _} (obs : α → β) (inj : Function.Injective obs)
    {x y : α} (h : HEq (obs x) (obs y)) : x = y := inj (eq_of_heq h)
set_option linter.defProp false in
noncomputable def seedMappedElementTyped (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  eq_of_observation (α := (identityFieldPath .carrier (σ ≫ a) (Term.reindex s σ)).obj x)
    Subtype.val Subtype.val_injective (seedMappedBody a s σ x p)
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end
