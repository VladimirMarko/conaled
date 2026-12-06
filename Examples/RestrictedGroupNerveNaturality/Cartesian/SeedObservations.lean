import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedComponents

/- SourceSeedSquareGeneric -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- ObservedSquare -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- ObservedInput -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
  (pointCast a s σ).hom (RecoveryActualPreservation.seedIso (σ ≫ a) (Term.reindex s σ)).hom
  (fun _ p => p.val) (fun _ => Subtype.val_injective)
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- BodyExact -/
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
noncomputable def bodyExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  seedMappedBody a s σ x p
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- FieldAppContext -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
      (identityFieldPath .carrier (σ ≫ a) (Term.reindex s σ)) (fieldPathComparison a s σ).hom x) q).val)
      (((fieldPathComparison a s σ).hom.app x q).val) := HEq.rfl
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- BodyContext -/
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
noncomputable def bodyContext (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (fieldAppContext a s σ x ((RecoveryActualPreservation.seedIso a s).hom.app
    ((liftSub (liftedDecode a) σ).mapElements.obj x) p)).trans (bodyExact a s σ x p)
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SeedAppContextInstance -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SeedAtContext -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- BodySeedAtContext -/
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
noncomputable def bodySeedAtContext (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (heq_of_eq (congrArg (fun q =>
    (((@NatTrans.app (total (liftedDecode (σ ≫ a))).Elements _ (Type (u+1)) _
      (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
        (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ))
      (identityFieldPath .carrier (σ ≫ a) (Term.reindex s σ)) (fieldPathComparison a s σ).hom x) q).val))
    (seedAtContext a s σ x p))).trans
      (bodyContext a s σ x p)
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SeedValueContextDirect -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- RightSeedLiteral -/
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
noncomputable def rightSeedLiteral (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  seedValueContextDirect (σ ≫ a) (Term.reindex s σ) x
      ((@Iso.hom (CategoryTheory.Functor (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))).Elements (Type (u+1))) _
      (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (pointFields a σ ≫ RecoveryPointedFields.newFields a σ))
      (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a)))
      (pointCast a s σ)).app x ((RecoveryPointedFields.preservationIso a σ s).hom.app
        ((pointFields a σ).mapElements.obj x) p))
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- BodyRightLiteral -/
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
noncomputable def bodyRightLiteral (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (bodySeedAtContext a s σ x p).trans (rightSeedLiteral a s σ x p).symm
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end
