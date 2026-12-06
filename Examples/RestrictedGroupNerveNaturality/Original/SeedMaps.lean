import Examples.RestrictedGroupNerveNaturality.Original.FieldIdentity
import Examples.RestrictedGroupNerveNaturality.Original.FieldMapCharts
import Examples.RestrictedGroupNerveNaturality.Original.FieldTransport

section SeedMapsAssembly
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySeedMaps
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
end SquareKit.Cubical.Presheaf.RecoverySeedMaps

end SeedMapsAssembly

section SeedFromChartPath
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySeedMaps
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
end SquareKit.Cubical.Presheaf.RecoverySeedMaps

end SeedFromChartPath

section SeedAssemblyFamilies
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoverySeedMaps
universe u
noncomputable def fromFamilies (Γ : Context.{u+1}) (P₀ P₁ A₀ A₁ B₀ B₁ U₀ U₁ : Family Γ) :=
  @fromNative Γ P₀ P₁ A₀ A₁ B₀ B₁ U₀ U₁
end SquareKit.Cubical.Presheaf.RecoverySeedMaps

end SeedAssemblyFamilies
