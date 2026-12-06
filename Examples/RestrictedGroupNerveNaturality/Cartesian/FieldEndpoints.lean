import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldMapCoherence
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeComparison
import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldTransport
import Examples.RestrictedGroupNerveNaturality.Cartesian.SeedCharts
import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldMaps
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeFields

/- FieldsFromLoopChartNamed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso fieldsReflIso StructuredPaths.fieldsFilling
variable {Γ Δ : Context.{u+1}} {A : Family Γ} {S : Family (total A)}
  (a : Term A) (s t : Term (reindex S (pair (𝟙 Γ) a)))
  (p : Term (homogeneousPath A a a))
  (h : Term (homogeneousPath (homogeneousPath A a a) (homogeneousRefl a) p)) (σ : Δ ⟶ Γ)
noncomputable def fromLoopChartNamed
    (FS : Filling S) (hFS : FS.Lawful)
    (GS : Filling (reindex S (liftSub A σ))) (hGS : GS.Lawful)
    (q : Term (homogeneousPath (reindex A σ) (Term.reindex a σ) (Term.reindex a σ)))
    (e : homogeneousReindex p σ = q)
    (k : Term (homogeneousPath (homogeneousPath (reindex A σ) (Term.reindex a σ) (Term.reindex a σ))
      (homogeneousRefl (Term.reindex a σ)) q))
    (L : Term (homogeneousPath (homogeneousPath (reindex A σ) (Term.reindex a σ) (Term.reindex a σ))
      (homogeneousRefl (Term.reindex a σ)) q))
    (eL : L = loopRetag (Term.reindex a σ) (homogeneousReindex p σ) q e
      (mappedHigher (sigmaIntro a s) (sigmaIntro a t) σ h))
    (K : Term (homogeneousPath _ L k)) :=
  RecoveryIdentityFields.mapPathChange _ _
    (fromLoopCompleteNamed a s t p h σ FS hFS GS hGS q e k L eL K)
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- NativeChartNamedStages -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryChartNamed
open CategoryTheory EquivalenceFamilies SmallUniverse
open RecoveryIdentityFields RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] loopRetag mappedHigher oldPath newPath oldLoop newLoop
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def familyCore := @fromLoopChartNamed (pointContext a)
  (total (reindex (liftedDecode a) σ)) (ambient a) (fieldFamily a)
noncomputable def pointCore := familyCore a σ (base a s)
noncomputable def sourceCore := pointCore a s σ (sourceLeft a s) (sourceRight a s)
noncomputable def pathCore := sourceCore a s σ (oldPath a s) (oldLoop a s) (delta a σ)
noncomputable def fillingCore := pathCore a s σ (oldFilling a) (oldFilling_lawful a) (newFilling a σ) (newFilling_lawful a σ)
noncomputable def newPathCore := fillingCore a s σ (newPath a s σ) (path_eq a s σ) (newLoop a s σ)
noncomputable def endpointCore := newPathCore a s σ (retaggedExact2 a s σ) (retaggedExact2_eq a s σ)
noncomputable def nativeMaps := endpointCore a s σ (inputCoherenceExact2 a s σ)
end SquareKit.Cubical.Cartesian.RecoveryChartNamed
end

/- FieldsAtInjective -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] fieldsAtIso
theorem fieldsAt_injective_heq {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
    (z₀ z₁ w₀ w₁ : Term (sigma A S))
    (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
    (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (hp : HEq p q)
    (x : Term (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)))
    (y : Term (reindex (StructuredPaths.fields w₀ w₁) (pair (𝟙 Γ) q)))
    (H : HEq (pathApp (Term.map (fieldsAtIso z₀ z₁ p).hom x))
      (pathApp (Term.map (fieldsAtIso w₀ w₁ q).hom y))) : HEq x y := by
  cases h₀
  cases h₁
  cases eq_of_heq hp
  exact heq_of_eq (Term.map_injective_of_iso (fieldsAtIso z₀ z₁ p) (pathApp_injective (eq_of_heq H)))
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsAtAcross -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison
universe u
attribute [local irreducible] fieldsAtIso
theorem fieldsAt_injective_across {Γ : Context.{u}}
    {A B : Family Γ} {S : Family (total A)} {T : Family (total B)}
    (hA : A = B) (hS : HEq S T)
    (z₀ z₁ : Term (sigma A S)) (w₀ w₁ : Term (sigma B T))
    (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
    (h₀ : HEq z₀ w₀) (h₁ : HEq z₁ w₁) (hp : HEq p q)
    (x : Term (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)))
    (y : Term (reindex (StructuredPaths.fields w₀ w₁) (pair (𝟙 Γ) q)))
    (H : HEq (pathApp (Term.map (fieldsAtIso z₀ z₁ p).hom x))
      (pathApp (Term.map (fieldsAtIso w₀ w₁ q).hom y))) : HEq x y := by
  cases hA
  cases eq_of_heq hS
  exact fieldsAt_injective_heq z₀ z₁ w₀ w₁ p q (eq_of_heq h₀) (eq_of_heq h₁) hp x y H
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsReindexStructureComp -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
open CategoryTheory
universe u
theorem reindexed_comp {Γ Δ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
    (z : Term (sigma A S)) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    HEq (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed σ z))
      (reindexed (A := A) (S := S) (τ ≫ σ) z) :=
  heq_of_eq (Term.reindex_comp z σ τ)
end SquareKit.Cubical.Cartesian.RecoveryFieldsFamily
end

/- FieldsReindexComposition -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
theorem homogeneousReindex_comp {Γ Δ Θ : Context.{u}} {A : Family Γ} {x y : Term A}
    (p : Term (homogeneousPath A x y)) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    homogeneousReindex (homogeneousReindex p σ) τ = homogeneousReindex p (τ ≫ σ) := by
  apply pathApp_injective
  rfl
attribute [local irreducible] fieldsReindexIso fieldsAtIso fieldsAlongReindexIso
variable {Γ Δ Θ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁)) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
theorem fieldsReindex_comp_body
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) (τ ≫ σ))) :
    HEq (pathApp (Term.map (fieldsAtIso (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed (A := A) (S := S) σ z₀)) (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed (A := A) (S := S) σ z₁))
      (homogeneousReindex (homogeneousReindex p σ) τ)).hom
      (Term.map (fieldsReindexIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) τ).hom
        (Term.map (Functor.whiskerLeft τ.mapElements (fieldsReindexIso z₀ z₁ p σ).hom) t))))
      (pathApp (Term.map (fieldsAtIso (reindexed (τ ≫ σ) z₀) (reindexed (τ ≫ σ) z₁)
        (homogeneousReindex p (τ ≫ σ))).hom (Term.map (fieldsReindexIso z₀ z₁ p (τ ≫ σ)).hom t))) := by
  let v := Term.map (Functor.whiskerLeft (τ ≫ σ).mapElements (fieldsAtIso z₀ z₁ p).hom) t
  have hL := fieldsReindex_chart_body (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) τ
    (Term.map (Functor.whiskerLeft τ.mapElements (fieldsReindexIso z₀ z₁ p σ).hom) t)
  have e := congrArg (fun f : reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) σ ⟶
      FieldsAlong.family (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) => Term.map (Functor.whiskerLeft τ.mapElements f) t)
    (fieldsReindex_square z₀ z₁ p σ)
  have hM := congrArg (fun w => pathApp (Term.map (pathReindexIso
    (reindex (reindex S (liftSub A σ)) (FieldsAlong.evaluation (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)))
    (FieldsAlong.zero (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ))
    (FieldsAlong.one (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ)) τ).hom w)) e
  have hA := fieldsAlong_reindex_body z₀ z₁ p σ τ v
  have hR := fieldsReindex_chart_body z₀ z₁ p (τ ≫ σ) t
  exact hL.trans ((heq_of_eq hM).trans (hA.trans hR.symm))

theorem fieldsReindex_comp_heq
    (t : Term (reindex (reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p)) (τ ≫ σ))) :
    HEq (Term.map (fieldsReindexIso (reindexed σ z₀) (reindexed σ z₁) (homogeneousReindex p σ) τ).hom
      (Term.map (Functor.whiskerLeft τ.mapElements (fieldsReindexIso z₀ z₁ p σ).hom) t))
    (Term.map (fieldsReindexIso z₀ z₁ p (τ ≫ σ)).hom t) := by
  let core := fieldsAt_injective_across
    (A := reindex (reindex A σ) τ) (S := reindex (reindex S (liftSub A σ)) (liftSub (reindex A σ) τ))
    (B := reindex A (τ ≫ σ)) (T := reindex S (liftSub A (τ ≫ σ)))
    rfl HEq.rfl
  let stage := core
    (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed (A := A) (S := S) σ z₀)) (reindexed (A := reindex A σ) (S := reindex S (liftSub A σ)) τ (reindexed (A := A) (S := S) σ z₁))
    (reindexed (τ ≫ σ) z₀) (reindexed (τ ≫ σ) z₁)
    (homogeneousReindex (homogeneousReindex p σ) τ) (homogeneousReindex p (τ ≫ σ))
  have result := stage
    (reindexed_comp z₀ σ τ) (reindexed_comp z₁ σ τ) (heq_of_eq (homogeneousReindex_comp p σ τ))
    _ _ (fieldsReindex_comp_body z₀ z₁ p σ τ t)
  exact result
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- FieldsReindexCast -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
open CategoryTheory StructuredIdentity StructuredIdentity.UaComparison RecoveryFieldsFamily
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ w₀ w₁ : Term (sigma A S))
  (p : Term (SigmaPaths.base z₀ z₁)) (q : Term (SigmaPaths.base w₀ w₁))
  (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (hp : HEq p q) (σ : Δ ⟶ Γ)
include h₀ h₁ hp in
theorem fields_reindexed_eq :
    reindex (StructuredPaths.fields (reindexed σ z₀) (reindexed σ z₁)) (pair (𝟙 Δ) (homogeneousReindex p σ)) =
    reindex (StructuredPaths.fields (reindexed σ w₀) (reindexed σ w₁)) (pair (𝟙 Δ) (homogeneousReindex q σ)) := by
  cases h₀
  cases h₁
  cases eq_of_heq hp
  rfl
attribute [local irreducible] fieldsReindexIso
theorem fieldsReindex_cast :
    Functor.whiskerLeft σ.mapElements (eqToHom (RecoveryPointedFields.fields_eq z₀ z₁ w₀ w₁ p q h₀ h₁ hp)) ≫
      (fieldsReindexIso w₀ w₁ q σ).hom =
    (fieldsReindexIso z₀ z₁ p σ).hom ≫ eqToHom (fields_reindexed_eq z₀ z₁ w₀ w₁ p q h₀ h₁ hp σ) := by
  cases h₀
  cases h₁
  cases eq_of_heq hp
  simp only [eqToHom_refl, Category.comp_id]
  change (𝟙 _) ≫ _ = _
  exact Category.id_comp _
end SquareKit.Cubical.Cartesian.RecoveryFieldsPresentation
end

/- IdentityFieldOutput -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def fieldsAtPoint :
    reindex (reindex (uaFields .carrier a s) (identityFieldBase .carrier a))
      (liftSub (liftedDecode a) σ) ≅
    reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ)) (identityFieldBase .carrier (σ ≫ a)) :=
  Functor.isoWhiskerLeft (RecoverySourceSeed.pointFields a σ).mapElements (RecoveryPointedFields.uaFieldsIso a σ s) ≪≫
    eqToIso (congrArg (reindex (uaFields .carrier (σ ≫ a) (Term.reindex s σ)))
      (RecoverySourceSeed.new_point_fields a σ))
noncomputable def actualOldFieldOutput
    (q : Term (reindex (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ))) :=
  Term.map (fieldsAtPoint a s σ).hom
    (Term.map (Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements
      (identityFieldEquivalence .carrier a s).1) q)
noncomputable def actualNewFieldOutput
    (q : Term (reindex (identityFieldPath .carrier a s) (liftSub (liftedDecode a) σ))) :=
  Term.map (identityFieldEquivalence .carrier (σ ≫ a) (Term.reindex s σ)).1
    (Term.map (RecoverySourceSeed.fieldPathComparison a s σ).hom q)
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- SourceSeedEndpoints -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoverySourceSeed
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem identitySource_reindex :
    (Term.reindex (identitySource .carrier a s)) (liftSub (liftedDecode a) σ) =
      identitySource .carrier (σ ≫ a) (Term.reindex s σ) := rfl
theorem identityTarget_reindex :
    (Term.reindex (identityTarget .carrier a)) (liftSub (liftedDecode a) σ) =
      identityTarget .carrier (σ ≫ a) := rfl
end SquareKit.Cubical.Cartesian.RecoverySourceSeed
end

/- WholeFieldsInjective -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoveryWholeFields
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁))
theorem component_injective (x : Γ.Elements) : Function.Injective ((fieldsToWhole z₀ z₁ p).app x) := by
  intro q r h
  have h' := congrArg ((StructuredPaths.wholeIso z₀ z₁).hom.app x) h
  rw [fieldsToWhole_components, fieldsToWhole_components] at h'
  exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
theorem map_injective : Function.Injective (Term.map (fieldsToWhole z₀ z₁ p)) := by
  intro q r h
  apply Term.ext
  intro x
  exact component_injective z₀ z₁ p x (congrArg (fun t => t.val x) h)
end SquareKit.Cubical.Cartesian.RecoveryWholeFields
end

/- IdentityFieldCharts -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def nativeFields :=
  reindex (StructuredPaths.fields (identitySource .carrier a s) (identityTarget .carrier a))
    (pair (𝟙 _) (selectedPath a s))
noncomputable def identityChart : reindex (uaFields .carrier a s) (identityFieldBase .carrier a) ≅ nativeFields a s :=
  fieldsReindexIso (sourceObject .carrier a s) (targetObject .carrier a)
    (uaPath .carrier a s) (identityFieldBase .carrier a)
noncomputable def fieldAlignment := eqToIso (RecoveryPointedFields.fields_eq
  (RecoveryFieldsFamily.reindexed (liftSub (liftedDecode a) σ) (identitySource .carrier a s))
  (RecoveryFieldsFamily.reindexed (liftSub (liftedDecode a) σ) (identityTarget .carrier a))
  (identitySource .carrier (σ ≫ a) (Term.reindex s σ)) (identityTarget .carrier (σ ≫ a))
  (homogeneousReindex (selectedPath a s) (liftSub (liftedDecode a) σ)) (selectedPath (σ ≫ a) (Term.reindex s σ))
  (RecoverySourceSeed.identitySource_reindex a s σ) (RecoverySourceSeed.identityTarget_reindex a σ)
  (heq_of_eq (RecoveryIdentityLoop.selectedPath_reindex a s σ)))
noncomputable def nativeComparison : reindex (nativeFields a s) (liftSub (liftedDecode a) σ) ≅ nativeFields (σ ≫ a) (Term.reindex s σ) :=
  fieldsReindexIso (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s)
    (liftSub (liftedDecode a) σ) ≪≫ fieldAlignment a s σ
noncomputable def outputChartMap : reindex (nativeFields a s) (liftSub (liftedDecode a) σ) ⟶ nativeFields (σ ≫ a) (Term.reindex s σ) :=
  Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (identityChart a s).inv ≫
    (fieldsAtPoint a s σ).hom ≫ (identityChart (σ ≫ a) (Term.reindex s σ)).hom
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- ProposedIdentityMap -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop
variable {Γ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a))
noncomputable def proposedMap : identityFieldPath .carrier a s ⟶ nativeFields a s :=
  (fieldsFromLoop (A := ambient a) (S := fieldFamily a) (base a s) (sourceLeft a s) (sourceRight a s)
    (oldPath a s) (oldLoop a s) (oldFilling a) (oldFilling_lawful a)).1
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end
