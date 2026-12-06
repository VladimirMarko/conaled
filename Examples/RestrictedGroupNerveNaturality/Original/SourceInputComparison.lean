import Examples.RestrictedGroupNerveNaturality.Original.SourceInputCharts

section SourceSeedSides
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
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
  (seedRightCanonical a s σ x p).trans (preservationPoint a s σ x p)
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedSides

section SourceSeedContextBridge
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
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
      (pair (𝟙 Δ) ((carrierPoint a).reindex σ))))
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
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedContextBridge

section SourceSeedSquareDirect
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def seedJoined (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (preservationWitnesses .carrier a s)
      (liftSub (liftedDecode a) σ ≫ identityFieldBase .carrier a)).obj x) :=
  (seedLeftContextual a s σ x p).trans (seedRightSide a s σ x p).symm

end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedSquareDirect

section SourceSeedComparisonMaps
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def canonicalPointHom :=
  @Iso.hom (Family (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))) _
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
      (pointCast a s σ)

theorem pointCast_hom_canonical : (pointCast a s σ).hom = canonicalPointHom a s σ := rfl

theorem preservationAtPoint_hom_canonical :
    (preservationAtPoint a s σ).hom =
      Functor.whiskerLeft (pointFields a σ).mapElements (RecoveryPointedFields.preservationIso a σ s).hom ≫
        canonicalPointHom a s σ := rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedComparisonMaps

section SourceSeedFieldPathElement
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem fieldPath_element (x : (total (liftedDecode (σ ≫ a))).Elements)
    (q : (reindex (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ)).obj x) :
    HEq (((fieldPathComparison a s σ).hom.app x q).val)
      ((piReindex _ _ (liftSub (liftedDecode a) σ)).app x q.val) := HEq.rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedFieldPathElement

section SourceSeedMappedBody
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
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
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedMappedBody

section SourceSeedMappedElementTyped
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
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
  eq_of_observation (α := (identityFieldPath .carrier (σ ≫ a) (s.reindex σ)).obj x)
    Subtype.val Subtype.val_injective (seedMappedBody a s σ x p)
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedMappedElementTyped

section SourceSeedSquareGeneric
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory
universe u
theorem square_of_components {Ξ Ω : Context.{u}} {A B : Family Ξ}
    {C D E : Family Ω} (ρ : Ω ⟶ Ξ) (f : A ⟶ B)
    (g : reindex B ρ ⟶ E) (j : reindex A ρ ⟶ C) (k : C ⟶ D) (l : D ⟶ E)
    (H : ∀ (x : Ω.Elements) (p : (reindex A ρ).obj x),
      g.app x (f.app (ρ.mapElements.obj x) p) = l.app x (k.app x (j.app x p))) :
    Functor.whiskerLeft ρ.mapElements f ≫ g = (j ≫ k) ≫ l := by
  ext x p
  exact H x p
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSeedSquareGeneric

section ObservedSquare
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory
universe u v
theorem square_of_observations {Ξ Ω : Context.{u}} {A B : Family Ξ}
    {C D E : Family Ω} (ρ : Ω ⟶ Ξ) (f : A ⟶ B)
    (g : reindex B ρ ⟶ E) (j : reindex A ρ ⟶ C) (k : C ⟶ D) (l : D ⟶ E)
    {V : Ω.Elements → Sort v} (obs : ∀ x, E.obj x → V x) (inj : ∀ x, Function.Injective (obs x))
    (H : ∀ (x : Ω.Elements) (p : (reindex A ρ).obj x),
      HEq (obs x (g.app x (f.app (ρ.mapElements.obj x) p))) (obs x (l.app x (k.app x (j.app x p))))) :
    Functor.whiskerLeft ρ.mapElements f ≫ g = (j ≫ k) ≫ l :=
  square_of_components ρ f g j k l (fun x p => inj x (eq_of_heq (H x p)))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end ObservedSquare

section ObservedInput
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
attribute [local irreducible] RecoveryActualPreservation.seedIso fieldPathComparison
  RecoveryPointedFields.preservationIso pointCast
set_option linter.defProp false in
noncomputable def observedSquareInput := square_of_observations
  (Ξ := total (liftedDecode a)) (Ω := total (liftedDecode (σ ≫ a)))
  (liftSub (liftedDecode a) σ) (RecoveryActualPreservation.seedIso a s).hom
  (fieldPathComparison a s σ).hom
  (Functor.whiskerLeft (pointFields a σ).mapElements (RecoveryPointedFields.preservationIso a σ s).hom)
  (pointCast a s σ).hom (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ)).hom
  (fun _ p => p.val) (fun _ => Subtype.val_injective)
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end ObservedInput

section BodyExact
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def bodyExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  seedMappedBody a s σ x p
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end BodyExact

section FieldAppContext
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem fieldAppContext (x : (total (liftedDecode (σ ≫ a))).Elements)
    (q : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ)).obj x) :
    HEq (((@NatTrans.app (total (liftedDecode (σ ≫ a))).Elements _ (Type (u+1)) _
      (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
        (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ))
      (identityFieldPath .carrier (σ ≫ a) (s.reindex σ)) (fieldPathComparison a s σ).hom x) q).val)
      (((fieldPathComparison a s σ).hom.app x q).val) := HEq.rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end FieldAppContext

section BodyContext
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def bodyContext (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (fieldAppContext a s σ x ((RecoveryActualPreservation.seedIso a s).hom.app
    ((liftSub (liftedDecode a) σ).mapElements.obj x) p)).trans (bodyExact a s σ x p)
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end BodyContext

section SeedAppContextInstance
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
theorem seedAppContextInstance (x : (total (liftedDecode a)).Elements)
    (p : (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)).obj x) :
    (@NatTrans.app (total (liftedDecode a)).Elements (CategoryTheory.Functor.Elements.instCategory (F := total (liftedDecode a))) (Type (u+1)) _
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (identityFieldPath .carrier a s) (RecoveryActualPreservation.seedIso a s).hom x) p =
      (RecoveryActualPreservation.seedIso a s).hom.app x p := rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SeedAppContextInstance

section SeedAtContext
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem seedAtContext (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :
    (@NatTrans.app (total (liftedDecode a)).Elements
      (CategoryTheory.Functor.Elements.instCategory (F := total (liftedDecode a))) (Type (u+1)) _
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (identityFieldPath .carrier a s) (RecoveryActualPreservation.seedIso a s).hom
      ((NatTrans.mapElements (F := total (liftedDecode (σ ≫ a))) (G := total (liftedDecode a))
        (liftSub (liftedDecode a) σ)).obj x)) p =
    (RecoveryActualPreservation.seedIso a s).hom.app ((liftSub (liftedDecode a) σ).mapElements.obj x) p :=
  seedAppContextInstance a s ((NatTrans.mapElements (F := total (liftedDecode (σ ≫ a)))
    (G := total (liftedDecode a)) (liftSub (liftedDecode a) σ)).obj x) p
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SeedAtContext

section BodySeedAtContext
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def bodySeedAtContext (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (heq_of_eq (congrArg (fun q =>
    (((@NatTrans.app (total (liftedDecode (σ ≫ a))).Elements _ (Type (u+1)) _
      (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
        (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ))
      (identityFieldPath .carrier (σ ≫ a) (s.reindex σ)) (fieldPathComparison a s σ).hom x) q).val))
    (seedAtContext a s σ x p))).trans
      (bodyContext a s σ x p)
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end BodySeedAtContext

section SeedValueContextDirect
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
theorem seedValueContextDirect (x : (total (liftedDecode a)).Elements)
    (p : (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)).obj x) :
    HEq (((@NatTrans.app (total (liftedDecode a)).Elements (CategoryTheory.Functor.Elements.instCategory (F := total (liftedDecode a))) (Type (u+1)) _
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (identityFieldPath .carrier a s) (RecoveryActualPreservation.seedIso a s).hom x) p).val)
      (((RecoveryActualPreservation.seedIso a s).hom.app x p).val) := HEq.rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SeedValueContextDirect

section RightSeedLiteral
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def rightSeedLiteral (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  seedValueContextDirect (σ ≫ a) (s.reindex σ) x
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
      (pointCast a s σ)).app x ((RecoveryPointedFields.preservationIso a σ s).hom.app
        ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end RightSeedLiteral

section BodyRightLiteral
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def bodyRightLiteral (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (bodySeedAtContext a s σ x p).trans (rightSeedLiteral a s σ x p).symm
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end BodyRightLiteral

section ContextApplication
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory
universe u
theorem context_application {Γ Δ : Context.{u}} (h : Γ = Δ)
    {A B : Family Γ} {C D : Family Δ} (hA : HEq A C) (hB : HEq B D)
    (f : A ⟶ B) (g : C ⟶ D) (hf : HEq f g)
    (x : Γ.Elements) (y : Δ.Elements) (hx : HEq x y)
    (p : A.obj x) (q : C.obj y) (hp : HEq p q) :
    HEq (f.app x p) (g.app y q) := by
  cases h
  cases eq_of_heq hA
  cases eq_of_heq hB
  cases eq_of_heq hf
  cases eq_of_heq hx
  cases eq_of_heq hp
  rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end ContextApplication

section PointCastRawCategory
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def pointCastRawCategory (x : (total (liftedDecode (σ ≫ a))).Elements)
    (q : ((pointFields a σ).mapElements ⋙ reindex
      (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (RecoveryPointedFields.newFields a σ)).obj x) :=
  context_application
    (Γ := total (liftedDecode (σ ≫ a)))
    (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))
    (A := Functor.comp
      (C := (total (reindex (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
        (pair (𝟙 Δ) ((carrierPoint a).reindex σ)))).Elements)
      (pointFields a σ).mapElements
      (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (RecoveryPointedFields.newFields a σ)))
    (B := (reindex (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))) (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (identityFieldBase .carrier (σ ≫ a))))
    (C := (reindex (homogeneousPath
        (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
        (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
          (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
        (targetStructure .carrier (σ ≫ a))) (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)))
    (D := (reindex (homogeneousPath
        (reindex (targetCarrier (σ ≫ a)) (projection (targetData .carrier (σ ≫ a))))
        (Term.map (Functor.whiskerLeft (projection (targetData .carrier (σ ≫ a))).mapElements
          (carrierEquivalence (σ ≫ a)).1) (sourceStructure .carrier (σ ≫ a) (s.reindex σ)))
        (targetStructure .carrier (σ ≫ a))) (identityFieldBase .carrier (σ ≫ a))))
    rfl HEq.rfl HEq.rfl (pointCast a s σ).hom (@Iso.hom (Family (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))) _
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
      (pointCast a s σ)) HEq.rfl x x HEq.rfl q q HEq.rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end PointCastRawCategory

section PointCastSeedRawCategory
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def pointCastSeedRawCategory (x : (total (liftedDecode (σ ≫ a))).Elements)
    (q : ((pointFields a σ).mapElements ⋙ reindex
      (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (RecoveryPointedFields.newFields a σ)).obj x) :=
  heq_of_eq (congrArg (fun z => (((@NatTrans.app (total (liftedDecode (σ ≫ a))).Elements
      (CategoryTheory.Functor.Elements.instCategory (F := total (liftedDecode (σ ≫ a)))) (Type (u+1)) _
      (reindex (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (identityFieldBase .carrier (σ ≫ a)))
      (identityFieldPath .carrier (σ ≫ a) (s.reindex σ))
      (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ)).hom x) z).val)) (eq_of_heq (pointCastRawCategory a s σ x q)))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end PointCastSeedRawCategory

section BodyCastRawCategory
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def bodyCastRawCategory (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (bodyRightLiteral a s σ x p).trans
    (pointCastSeedRawCategory a s σ x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app
        ((pointFields a σ).mapElements.obj x) p)).symm
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end BodyCastRawCategory

section WhiskerApplication
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory
universe u
theorem whisker_application {Ξ Ω : Context.{u}} {A B : Family Ξ}
    (ρ : Ω ⟶ Ξ) (f : A ⟶ B) (x : Ω.Elements) (p : A.obj (ρ.mapElements.obj x)) :
    HEq ((Functor.whiskerLeft ρ.mapElements f).app x p)
      (f.app (ρ.mapElements.obj x) p) := HEq.rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end WhiskerApplication

section WhiskerContextExact
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def whiskerContextExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  context_application
    (Γ := total (liftedDecode (σ ≫ a)))
    (Δ := total (reindex (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)) (pair (𝟙 Δ) ((carrierPoint a).reindex σ))))
    (A := reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a))) (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))) (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)) (liftSub (liftedDecode a) σ))
    (B := Functor.comp (C := (total (reindex (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)) (pair (𝟙 Δ) ((carrierPoint a).reindex σ)))).Elements) (pointFields a σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (RecoveryPointedFields.newFields a σ)))
    (C := reindex (reindex (preservationWitnesses .carrier a s) (RecoveryPointedFields.oldFields a σ)) (pointFields a σ))
    (D := reindex (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (RecoveryPointedFields.newFields a σ)) (pointFields a σ))
    rfl HEq.rfl HEq.rfl (Functor.whiskerLeft (pointFields a σ).mapElements (RecoveryPointedFields.preservationIso a σ s).hom) (Functor.whiskerLeft (pointFields a σ).mapElements (RecoveryPointedFields.preservationIso a σ s).hom) HEq.rfl x x HEq.rfl p p HEq.rfl
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end WhiskerContextExact

section WhiskerAppliedExact
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def whiskerAppliedExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (whiskerContextExact a s σ x p).trans
    (whisker_application (pointFields a σ) (RecoveryPointedFields.preservationIso a σ s).hom x p)
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end WhiskerAppliedExact

section WhiskerObservedExact
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def whiskerObservedExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  heq_of_eq (congrArg (fun z => (((@NatTrans.app (total (liftedDecode (σ ≫ a))).Elements
      (CategoryTheory.Functor.Elements.instCategory (F := total (liftedDecode (σ ≫ a)))) (Type (u+1)) _
      (reindex (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (identityFieldBase .carrier (σ ≫ a)))
      (identityFieldPath .carrier (σ ≫ a) (s.reindex σ))
      (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ)).hom x) ((@NatTrans.app (total (liftedDecode (σ ≫ a))).Elements (CategoryTheory.Functor.Elements.instCategory (F := total (liftedDecode (σ ≫ a)))) (Type (u+1)) _ (Functor.comp
      (C := (total (reindex (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
        (pair (𝟙 Δ) ((carrierPoint a).reindex σ)))).Elements)
      (pointFields a σ).mapElements
      (reindex (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (RecoveryPointedFields.newFields a σ))) ((reindex (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))) (preservationWitnesses .carrier (σ ≫ a) (s.reindex σ)) (identityFieldBase .carrier (σ ≫ a)))) (pointCast a s σ).hom x) z)).val)) (eq_of_heq (whiskerAppliedExact a s σ x p)))
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end WhiskerObservedExact

section BodyFullyExact
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def bodyFullyExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (bodyCastRawCategory a s σ x p).trans (whiskerObservedExact a s σ x p).symm
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end BodyFullyExact

section SourceSquare
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def sourceSquare := observedSquareInput a s σ (bodyFullyExact a s σ)
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSquare

section SourceSquareNamed
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem source_square :
    Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements
      (RecoveryActualPreservation.seedIso a s).hom ≫ (fieldPathComparison a s σ).hom =
    (preservationAtPoint a s σ).hom ≫
      (RecoveryActualPreservation.seedIso (σ ≫ a) (s.reindex σ)).hom := by
  rw [preservationAtPoint_hom_canonical, ← pointCast_hom_canonical]
  exact sourceSquare a s σ
end SquareKit.Cubical.Presheaf.RecoverySourceSeed

end SourceSquareNamed
