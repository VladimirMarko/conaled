import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldAlignment
import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldEndpoints
import Examples.RestrictedGroupNerveNaturality.Cartesian.FieldMaps
import Examples.RestrictedGroupNerveNaturality.Cartesian.WholeComparison

/- NativeOldMapBoundary -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def genericOldMap :=
  oldLoopMap (A := ambient a) (S := fieldFamily a) (base a s) (sourceLeft a s) (sourceRight a s)
    (oldPath a s) (oldLoop a s) (delta a σ) (oldFilling a) (oldFilling_lawful a) ≫
  eqToHom (loopRetag_field_eq (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    ((Term.reindex (base a s)) (delta a σ)) ((Term.reindex (sourceLeft a s)) (delta a σ)) ((Term.reindex (sourceRight a s)) (delta a σ))
    (homogeneousReindex (oldPath a s) (delta a σ)) (newPath a s σ) (path_eq a s σ))
theorem genericOldMap_raw : HEq (genericOldMap a s σ) (rawOldMap a s σ) := HEq.rfl
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeNewMapBoundary -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def genericNewMap :=
  (homogeneousReindexIso (reindex (fieldFamily a) (pair (𝟙 _) (base a s))) (sourceLeft a s) (sourceRight a s) (delta a σ)).hom ≫
  (fieldsFromLoop (S := reindex (fieldFamily a) (liftSub (ambient a) (delta a σ)))
    ((Term.reindex (base a s)) (delta a σ)) ((Term.reindex (sourceLeft a s)) (delta a σ)) ((Term.reindex (sourceRight a s)) (delta a σ))
    (newPath a s σ) (newLoop a s σ) (newFilling a σ) (newFilling_lawful a σ)).1
theorem genericNewMap_raw : HEq (genericNewMap a s σ) (rawNewMap a s σ) := HEq.rfl
set_option linter.defProp false in
noncomputable def genericNewMap_new := (genericNewMap_raw a s σ).trans (heq_of_eq (rawNewMap_eq a s σ))
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- NativeChartStaged -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryIdentityFields
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def pathCore := RecoveryChartNamed.nativeMaps a s σ
noncomputable def familyCore := pathCore a s σ
  (reindex (Γ := pointContext a) (identityFieldPath .carrier a s) (delta a σ))
  (nativeFields (σ ≫ a) (Term.reindex s σ))
noncomputable def mapsCore := familyCore a s σ (rawOldMap a s σ) (rawNewMap a s σ)
noncomputable def domainCore := mapsCore a s σ rfl
noncomputable def codomainCore := domainCore a s σ rfl
noncomputable def oldCore := codomainCore a s σ (genericOldMap_raw a s σ)
noncomputable def rawChartMaps := oldCore a s σ (genericNewMap_raw a s σ)
end SquareKit.Cubical.Cartesian.RecoveryIdentityFields
end

/- SeedMapsAssembly -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySeedMaps
open CategoryTheory EquivalenceFamilies RecoveryFieldsFamily
universe u
variable {Γ : Context.{u+1}} {P₀ P₁ A₀ A₁ B₀ B₁ U₀ U₁ : Family Γ}
  (i₀ : P₀ ≅ A₀) (i₁ : P₁ ≅ A₁) (p : P₀ ≅ P₁)
  (c₀ : U₀ ≅ B₀) (c₁ : U₁ ≅ B₁) (u : U₀ ≅ U₁)
  (f₀ : A₀ ⟶ B₀) (f₁ : A₁ ⟶ B₁) (a : A₀ ⟶ A₁) (b : B₀ ⟶ B₁)
  (hs : i₀.hom ≫ a = p.hom ≫ i₁.hom)
  (ht : c₀.inv ≫ u.hom ≫ c₁.hom = b)
  (H : Term (homogeneousPath (maps A₀ B₁) (encodeMap (f₀ ≫ b)) (encodeMap (a ≫ f₁))))
noncomputable def fromNative : Term (homogeneousPath (maps P₁ U₁)
    (encodeMap (p.inv ≫ i₀.hom ≫ f₀ ≫ c₀.inv ≫ u.hom))
    (encodeMap (i₁.hom ≫ f₁ ≫ c₁.inv))) := by
  let K := RecoveryMapPath.conjugate (p.inv ≫ i₀.hom) c₁.inv H
  have hb : b ≫ c₁.inv = c₀.inv ≫ u.hom := by
    rw [← ht]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h0 : (p.inv ≫ i₀.hom) ≫ (f₀ ≫ b) ≫ c₁.inv = p.inv ≫ i₀.hom ≫ f₀ ≫ c₀.inv ≫ u.hom := by
    simp only [Category.assoc]
    rw [hb]
  have h1 : (p.inv ≫ i₀.hom) ≫ (a ≫ f₁) ≫ c₁.inv = i₁.hom ≫ f₁ ≫ c₁.inv := by
    calc
      _ = p.inv ≫ (i₀.hom ≫ a) ≫ f₁ ≫ c₁.inv := by simp only [Category.assoc]
      _ = _ := by rw [hs]; simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact relabelNative K (congrArg encodeMap h0) (congrArg encodeMap h1)
end SquareKit.Cubical.Cartesian.RecoverySeedMaps
end

/- SeedFromChartPath -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySeedMaps
open CategoryTheory EquivalenceFamilies RecoveryFieldsFamily
universe u
noncomputable def fromChartPath {Γ : Context.{u+1}} {A₀ B₁ : Family Γ}
    (f g : A₀ ⟶ B₁) (H : Term (homogeneousPath (maps A₀ B₁) (encodeMap f) (encodeMap g)))
    (P₀ P₁ A₁ B₀ U₀ U₁ : Family Γ)
    (i₀ : P₀ ≅ A₀) (i₁ : P₁ ≅ A₁) (p : P₀ ≅ P₁)
    (c₀ : U₀ ≅ B₀) (c₁ : U₁ ≅ B₁) (u : U₀ ≅ U₁)
    (f₀ : A₀ ⟶ B₀) (f₁ : A₁ ⟶ B₁) (a : A₀ ⟶ A₁) (b : B₀ ⟶ B₁)
    (ef : f = f₀ ≫ b) (eg : g = a ≫ f₁)
    (hs : i₀.hom ≫ a = p.hom ≫ i₁.hom)
    (ht : c₀.inv ≫ u.hom ≫ c₁.hom = b) :=
  fromNative i₀ i₁ p c₀ c₁ u f₀ f₁ a b hs ht
    (relabelNative H (congrArg encodeMap ef) (congrArg encodeMap eg))
noncomputable def mapPathEndpointsSeed {Ξ : Context.{u+1}} {A B : Family Ξ}
    (f g : A ⟶ B) (H : Term (homogeneousPath (maps A B) (encodeMap f) (encodeMap g)))
    (f' g' : A ⟶ B) (hf : f = f') (hg : g = g') :=
  fromChartPath f' g' (RecoveryIdentityFields.mapPathEndpoints f g H f' g' hf hg)
end SquareKit.Cubical.Cartesian.RecoverySeedMaps
end

/- NativeChartSeed -/
section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Cartesian.RecoveryChartSeed
open CategoryTheory EquivalenceFamilies SmallUniverse
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryFieldsFamily RecoveryCanonicalInputs RecoveryIdentityFields
universe u
attribute [local irreducible] fieldsFromLoop fieldsReindexIso
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def chartPathCore := RecoverySeedMaps.mapPathEndpointsSeed
  (A := reindex (Γ := pointContext a) (identityFieldPath .carrier a s) (delta a σ))
  (B := nativeFields (σ ≫ a) (Term.reindex s σ)) _ _ (rawChartMaps a s σ)
noncomputable def chartMapsCore := chartPathCore a s σ (oldMap a s σ) (newMap a s σ)
noncomputable def chartOldCore := chartMapsCore a s σ (rawOldMap_eq a s σ)
noncomputable def chartMaps := chartOldCore a s σ (rawNewMap_eq a s σ)
end SquareKit.Cubical.Cartesian.RecoveryChartSeed
end

/- SeedAssemblyFamilies -/
section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.RecoverySeedMaps
universe u
noncomputable def fromFamilies (Γ : Context.{u+1}) (P₀ P₁ A₀ A₁ B₀ B₁ U₀ U₁ : Family Γ) :=
  @fromNative Γ P₀ P₁ A₀ A₁ B₀ B₁ U₀ U₁
end SquareKit.Cubical.Cartesian.RecoverySeedMaps
end
