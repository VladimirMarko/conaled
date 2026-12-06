import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedObservations
import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedComponents
import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedEncoding
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeComparison

/- ContextApplication -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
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
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- PointCastRawCategory -/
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
noncomputable def pointCastRawCategory (x : (total (liftedDecode (σ ≫ a))).Elements)
    (q : ((pointFields a σ).mapElements ⋙ reindex
      (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (RecoveryPointedFields.newFields a σ)).obj x) :=
  context_application
    (Γ := total (liftedDecode (σ ≫ a)))
    (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))
    (A := Functor.comp
      (C := (total (reindex (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
        (pair (𝟙 Δ) (Term.reindex (carrierPoint a) σ)))).Elements)
      (pointFields a σ).mapElements
      (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (RecoveryPointedFields.newFields a σ)))
    (B := (reindex (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))) (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a))))
    (C := (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (pointFields a σ ≫ RecoveryPointedFields.newFields a σ)))
    (D := (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a))))
    rfl HEq.rfl HEq.rfl (pointCast a s σ).hom (@Iso.hom (CategoryTheory.Functor (total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))).Elements (Type (u+1))) _
      (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (pointFields a σ ≫ RecoveryPointedFields.newFields a σ))
      (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a)))
      (pointCast a s σ)) HEq.rfl x x HEq.rfl q q HEq.rfl
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- PointCastSeedRawCategory -/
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
noncomputable def pointCastSeedRawCategory (x : (total (liftedDecode (σ ≫ a))).Elements)
    (q : ((pointFields a σ).mapElements ⋙ reindex
      (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (RecoveryPointedFields.newFields a σ)).obj x) :=
  heq_of_eq (congrArg (fun z => (((@NatTrans.app (total (liftedDecode (σ ≫ a))).Elements
      (CategoryTheory.Functor.Elements.instCategory (F := total (liftedDecode (σ ≫ a)))) (Type (u+1)) _
      (reindex (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a)))
      (identityFieldPath .carrier (σ ≫ a) (Term.reindex s σ))
      (RecoveryActualPreservation.seedIso (σ ≫ a) (Term.reindex s σ)).hom x) z).val)) (eq_of_heq (pointCastRawCategory a s σ x q)))
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- BodyCastRawCategory -/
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
noncomputable def bodyCastRawCategory (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (bodyRightLiteral a s σ x p).trans
    (pointCastSeedRawCategory a s σ x
      ((RecoveryPointedFields.preservationIso a σ s).hom.app
        ((pointFields a σ).mapElements.obj x) p)).symm
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- WhiskerApplication -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory
universe u
theorem whisker_application {Ξ Ω : Context.{u}} {A B : Family Ξ}
    (ρ : Ω ⟶ Ξ) (f : A ⟶ B) (x : Ω.Elements) (p : A.obj (ρ.mapElements.obj x)) :
    HEq ((Functor.whiskerLeft ρ.mapElements f).app x p)
      (f.app (ρ.mapElements.obj x) p) := HEq.rfl
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- WhiskerContextExact -/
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
noncomputable def whiskerContextExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  context_application
    (Γ := total (liftedDecode (σ ≫ a)))
    (Δ := total (reindex (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)) (pair (𝟙 Δ) (Term.reindex (carrierPoint a) σ))))
    (A := reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a))) (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a)))) (preservationWitnesses .carrier a s) (identityFieldBase .carrier a)) (liftSub (liftedDecode a) σ))
    (B := Functor.comp (C := (total (reindex (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ)) (pair (𝟙 Δ) (Term.reindex (carrierPoint a) σ)))).Elements) (pointFields a σ).mapElements (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (RecoveryPointedFields.newFields a σ)))
    (C := reindex (reindex (preservationWitnesses .carrier a s) (RecoveryPointedFields.oldFields a σ)) (pointFields a σ))
    (D := reindex (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (RecoveryPointedFields.newFields a σ)) (pointFields a σ))
    rfl HEq.rfl HEq.rfl (Functor.whiskerLeft (pointFields a σ).mapElements (RecoveryPointedFields.preservationIso a σ s).hom) (Functor.whiskerLeft (pointFields a σ).mapElements (RecoveryPointedFields.preservationIso a σ s).hom) HEq.rfl x x HEq.rfl p p HEq.rfl
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- WhiskerAppliedExact -/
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
noncomputable def whiskerAppliedExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (whiskerContextExact a s σ x p).trans
    (whisker_application (pointFields a σ) (RecoveryPointedFields.preservationIso a σ s).hom x p)
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- WhiskerObservedExact -/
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
noncomputable def whiskerObservedExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  heq_of_eq (congrArg (fun z => (((@NatTrans.app (total (liftedDecode (σ ≫ a))).Elements
      (CategoryTheory.Functor.Elements.instCategory (F := total (liftedDecode (σ ≫ a)))) (Type (u+1)) _
      (reindex (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a)))))
        (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a)))
      (identityFieldPath .carrier (σ ≫ a) (Term.reindex s σ))
      (RecoveryActualPreservation.seedIso (σ ≫ a) (Term.reindex s σ)).hom x) ((@NatTrans.app (total (liftedDecode (σ ≫ a))).Elements (CategoryTheory.Functor.Elements.instCategory (F := total (liftedDecode (σ ≫ a)))) (Type (u+1)) _ (Functor.comp
      (C := (total (reindex (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))
        (pair (𝟙 Δ) (Term.reindex (carrierPoint a) σ)))).Elements)
      (pointFields a σ).mapElements
      (reindex (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (RecoveryPointedFields.newFields a σ))) ((reindex (Δ := total (reindex (targetData .carrier (σ ≫ a)) (pair (𝟙 Δ) (carrierPoint (σ ≫ a))))) (preservationWitnesses .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a)))) (pointCast a s σ).hom x) z)).val)) (eq_of_heq (whiskerAppliedExact a s σ x p)))
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- BodyFullyExact -/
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
noncomputable def bodyFullyExact (x : (total (liftedDecode (σ ≫ a))).Elements)
    (p : (reindex (Γ := total (liftedDecode a)) (Δ := total (liftedDecode (σ ≫ a)))
      (reindex (Δ := total (reindex (targetData .carrier a) (pair (𝟙 Γ) (carrierPoint a))))
        (preservationWitnesses .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ)).obj x) :=
  (bodyCastRawCategory a s σ x p).trans (whiskerObservedExact a s σ x p).symm
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSquare -/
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
noncomputable def sourceSquare := observedSquareInput a s σ (bodyFullyExact a s σ)
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- SourceSquareNamed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem source_square :
    Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements
      (RecoveryActualPreservation.seedIso a s).hom ≫ (fieldPathComparison a s σ).hom =
    (preservationAtPoint a s σ).hom ≫
      (RecoveryActualPreservation.seedIso (σ ≫ a) (Term.reindex s σ)).hom := by
  rw [preservationAtPoint_hom_canonical, ← pointCast_hom_canonical]
  exact sourceSquare a s σ
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- ActualSeedComplete -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySeedAssembled
open CategoryTheory EquivalenceFamilies SmallUniverse
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def actualMapsComplete := actualMaps a s σ (RecoverySourceSeed.source_square a s σ)
  (RecoveryIdentityFields.loop_eq_proposed a s)
  (RecoveryIdentityFields.loop_eq_proposed (σ ≫ a) (Term.reindex s σ))
noncomputable def mappedSeedComplete := mappedSeedComparison a s σ (RecoverySourceSeed.source_square a s σ)
  (RecoveryIdentityFields.loop_eq_proposed a s)
  (RecoveryIdentityFields.loop_eq_proposed (σ ≫ a) (Term.reindex s σ))
noncomputable def wholeMapsComplete := RecoveryActualWholeMaps.fromSeed a σ s (mappedSeedComplete a s σ)
end SquareKit.Cubical.Cartesian.RecoverySeedAssembled
end
