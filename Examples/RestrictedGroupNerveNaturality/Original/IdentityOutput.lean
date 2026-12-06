import Examples.RestrictedGroupNerveNaturality.Original.FieldMapCharts
import Examples.RestrictedGroupNerveNaturality.Original.FieldReconstruction

section WholeFieldsCancel
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeFields
open CategoryTheory EquivalenceFamilies StructuredIdentity StructuredIdentity.UaComparison
universe u
variable {Γ : Context.{u}} {A : Family Γ} {S : Family (total A)}
  (z₀ z₁ : Term (sigma A S)) (p : Term (SigmaPaths.base z₀ z₁))
  {C : Family Γ} (f g : C ⟶ reindex (StructuredPaths.fields z₀ z₁) (pair (𝟙 Γ) p))
theorem cancel_map (h : f ≫ fieldsToWhole z₀ z₁ p = g ≫ fieldsToWhole z₀ z₁ p) : f = g := by
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro q
  exact component_injective z₀ z₁ p x (congrArg (fun m => m.app x q) h)
end SquareKit.Cubical.Presheaf.RecoveryWholeFields

end WholeFieldsCancel

section IdentityWholeCharts
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def identityWholeChart := homogeneousReindexIso (objects .carrier _)
  (sourceObject .carrier a s) (targetObject .carrier a) (identityFieldBase .carrier a)
noncomputable def nativeReconstruction := fieldsToWhole (identitySource .carrier a s)
  (identityTarget .carrier a) (selectedPath a s)
theorem identity_square :
    Functor.whiskerLeft (identityFieldBase .carrier a).mapElements
      (fieldsToWhole (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s)) ≫
      (identityWholeChart a s).hom = (identityChart a s).hom ≫ nativeReconstruction a s :=
  map_square (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s) (identityFieldBase .carrier a)
noncomputable def wholeAtPoint :=
  Functor.isoWhiskerLeft (RecoverySourceSeed.pointFields a σ).mapElements (RecoveryActualWhole.wholeIso a σ s) ≪≫
    eqToIso (congrArg (reindex (homogeneousPath (objects .carrier _) (sourceObject .carrier (σ ≫ a) (s.reindex σ))
      (targetObject .carrier (σ ≫ a)))) (RecoverySourceSeed.new_point_fields a σ))
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityWholeCharts

section IdentityWholePointSquare
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem reindex_eq_square {X Y : Context.{u+1}} {A B : Family Y}
    (f : A ⟶ B) (α β : X ⟶ Y) (h : α = β) :
    Functor.whiskerLeft α.mapElements f ≫ eqToHom (congrArg (reindex B) h) =
    eqToHom (congrArg (reindex A) h) ≫ Functor.whiskerLeft β.mapElements f := by
  cases h
  simp

theorem paste_two {C : Type _} [Category C] {A B D E F G : C}
    (f : A ⟶ B) (g : D ⟶ E) (k : F ⟶ G)
    (i : A ⟶ D) (j : B ⟶ E) (l : D ⟶ F) (m : E ⟶ G)
    (h : f ≫ j = i ≫ g) (h2 : g ≫ m = l ≫ k) :
    f ≫ (j ≫ m) = (i ≫ l) ≫ k := by
  rw [← Category.assoc, h, Category.assoc, h2, ← Category.assoc]

theorem point_square :
    Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements
      (Functor.whiskerLeft (identityFieldBase .carrier a).mapElements
        (fieldsToWhole (sourceObject .carrier a s) (targetObject .carrier a) (uaPath .carrier a s))) ≫
      (wholeAtPoint a s σ).hom =
    (fieldsAtPoint a s σ).hom ≫ Functor.whiskerLeft (identityFieldBase .carrier (σ ≫ a)).mapElements
      (fieldsToWhole (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))
        (uaPath .carrier (σ ≫ a) (s.reindex σ))) := by
  have h := congrArg (Functor.whiskerLeft (RecoverySourceSeed.pointFields a σ).mapElements)
    (RecoveryActualWhole.reconstruction_square a σ s)
  have k := reindex_eq_square
    (fieldsToWhole (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))
      (uaPath .carrier (σ ≫ a) (s.reindex σ)))
    _ _ (RecoverySourceSeed.new_point_fields a σ)
  simp only [Functor.whiskerLeft_comp] at h
  exact paste_two _ _ _ _ _ _ _ h k
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityWholePointSquare

section IdentityNativeSquare
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def nativeWholeComparison :=
  homogeneousReindexIso (objects .carrier _) (identitySource .carrier a s) (identityTarget .carrier a)
    (liftSub (liftedDecode a) σ) ≪≫
  eqToIso (congrArg₂ (homogeneousPath (objects .carrier _))
    (RecoverySourceSeed.identitySource_reindex a s σ) (RecoverySourceSeed.identityTarget_reindex a σ))
theorem native_square :
    Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (nativeReconstruction a s) ≫
      (nativeWholeComparison a s σ).hom =
    (nativeComparison a s σ).hom ≫ nativeReconstruction (σ ≫ a) (s.reindex σ) := by
  have h := map_square (identitySource .carrier a s) (identityTarget .carrier a) (selectedPath a s)
    (liftSub (liftedDecode a) σ)
  have k := align_square
    (RecoveryFieldsFamily.reindexed (liftSub (liftedDecode a) σ) (identitySource .carrier a s))
    (RecoveryFieldsFamily.reindexed (liftSub (liftedDecode a) σ) (identityTarget .carrier a))
    (identitySource .carrier (σ ≫ a) (s.reindex σ)) (identityTarget .carrier (σ ≫ a))
    (homogeneousReindex (selectedPath a s) (liftSub (liftedDecode a) σ)) (selectedPath (σ ≫ a) (s.reindex σ))
    (RecoverySourceSeed.identitySource_reindex a s σ) (RecoverySourceSeed.identityTarget_reindex a σ)
    (heq_of_eq (RecoveryIdentityLoop.selectedPath_reindex a s σ))
  exact paste_two _ _ _ _ _ _ _ h k
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityNativeSquare

section WholeCastBodies
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeCast
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity
universe u
variable {Γ Δ : Context.{u+1}}
theorem endpoints {A : Family Γ} (z₀ z₁ w₀ w₁ : Term A) (h₀ : z₀ = w₀) (h₁ : z₁ = w₁)
    (x y : Γ.Elements) (p : (homogeneousPath A z₀ z₁).obj x) (f : x ⟶ y) (r : (interval Γ).obj y) :
    ((eqToHom (congrArg₂ (homogeneousPath A) h₀ h₁)).app x p).val.val f r = p.val.val f r := by
  cases h₀
  cases h₁
  rfl

theorem contexts (z₀ z₁ : Term (objects .carrier Γ)) (α β : Δ ⟶ Γ) (h : α = β)
    (x y : Δ.Elements) (p : (reindex (homogeneousPath (objects .carrier Γ) z₀ z₁) α).obj x)
    (f : x ⟶ y) (r : (interval Δ).obj y) :
    ((eqToHom (congrArg (reindex (homogeneousPath (objects .carrier Γ) z₀ z₁)) h)).app x p).val.val
      (β.mapElements.map f) r = p.val.val (α.mapElements.map f) r := by
  cases h
  rfl
theorem contexts_heq {A : Family Γ} (z₀ z₁ : Term A) (α β : Δ ⟶ Γ) (h : α = β)
    (x y : Δ.Elements) (p : (reindex (homogeneousPath A z₀ z₁) α).obj x)
    (f : x ⟶ y) (r : (interval Δ).obj y) :
    HEq (((eqToHom (congrArg (reindex (homogeneousPath A z₀ z₁)) h)).app x p).val.val
      (β.mapElements.map f) r) (p.val.val (α.mapElements.map f) r) := by
  cases h
  rfl
theorem contexts_chart {A : Family Γ} (z₀ z₁ : Term A) (α β : Δ ⟶ Γ) (h : α = β)
    (x y : Δ.Elements) (p : (reindex (homogeneousPath A z₀ z₁) α).obj x)
    (f : x ⟶ y) (r : (interval Δ).obj y) :
    HEq (((homogeneousReindexIso A z₀ z₁ β).hom.app x
      ((eqToHom (congrArg (reindex (homogeneousPath A z₀ z₁)) h)).app x p)).val.val f r)
      (p.val.val (α.mapElements.map f) r) :=
  contexts_heq z₀ z₁ α β h x y p f r
theorem contexts_chart_eq (z₀ z₁ : Term (objects .carrier Γ)) (α β : Δ ⟶ Γ) (h : α = β)
    (x y : Δ.Elements) (p : (reindex (homogeneousPath (objects .carrier Γ) z₀ z₁) α).obj x)
    (f : x ⟶ y) (r : (interval Δ).obj y) :
    ((homogeneousReindexIso (objects .carrier Γ) z₀ z₁ β).hom.app x
      ((eqToHom (congrArg (reindex (homogeneousPath (objects .carrier Γ) z₀ z₁)) h)).app x p)).val.val f r =
      p.val.val (α.mapElements.map f) r :=
  contexts z₀ z₁ α β h x y p f r
theorem inverse_body {A : Family Γ} (z₀ z₁ : Term A) (α : Δ ⟶ Γ)
    (x y : Δ.Elements) (p : (homogeneousPath (reindex A α) (z₀.reindex α) (z₁.reindex α)).obj x)
    (f : x ⟶ y) (r : (interval Δ).obj y) :
    ((homogeneousReindexIso A z₀ z₁ α).inv.app x p).val.val (α.mapElements.map f) r = p.val.val f r :=
  piInverseValue_map (A := interval Γ) (B := reindex A (projection (interval Γ))) α p.val f r
end SquareKit.Cubical.Presheaf.RecoveryWholeCast

end WholeCastBodies

section WholeReindexComposition
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeComposition
open CategoryTheory EquivalenceFamilies
universe u
theorem reindex_comp {Γ Δ Θ : Context.{u}} (A : Family Γ) (a b : Term A)
    (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ) :
    Functor.whiskerLeft τ.mapElements (homogeneousReindexIso A a b σ).hom ≫
      (homogeneousReindexIso (reindex A σ) (a.reindex σ) (b.reindex σ) τ).hom =
    (homogeneousReindexIso A a b (τ ≫ σ)).hom := rfl
end SquareKit.Cubical.Presheaf.RecoveryWholeComposition

end WholeReindexComposition

section WholeIsoNaturality
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryWholeIso
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A : Family Γ}
attribute [local irreducible] homogeneousReindexIso
theorem endpoints (z₀ z₁ w₀ w₁ : Term A) (h₀ : z₀ = w₀) (h₁ : z₁ = w₁) (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (eqToHom (congrArg₂ (homogeneousPath A) h₀ h₁)) ≫
      (homogeneousReindexIso A w₀ w₁ σ).hom =
    (homogeneousReindexIso A z₀ z₁ σ).hom ≫
      eqToHom (congrArg₂ (homogeneousPath (reindex A σ))
        (congrArg (fun z : Term A => z.reindex σ) h₀) (congrArg (fun z : Term A => z.reindex σ) h₁)) := by
  cases h₀
  cases h₁
  simp only [eqToHom_refl, Category.comp_id]
  change (𝟙 _) ≫ _ = _
  exact Category.id_comp _
theorem contexts (z₀ z₁ : Term A) (α β : Δ ⟶ Γ) (h : α = β) :
    eqToHom (congrArg (reindex (homogeneousPath A z₀ z₁)) h) ≫
      (homogeneousReindexIso A z₀ z₁ β).hom =
    (homogeneousReindexIso A z₀ z₁ α).hom ≫
      eqToHom (congrArg (fun ρ => homogeneousPath (reindex A ρ) (z₀.reindex ρ) (z₁.reindex ρ)) h) := by
  cases h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
end SquareKit.Cubical.Presheaf.RecoveryWholeIso

end WholeIsoNaturality

section WholeTransportPasting
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeIso
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {A B D E F G H I J : C}
theorem post_eq {X Y Z : C} {f g : X ⟶ Y} (h : f = g) (k : Y ⟶ Z) : f ≫ k = g ≫ k :=
  congrArg (fun m => m ≫ k) h
theorem post_reverse {W X Y Z : C} {f : W ⟶ X} {g : X ⟶ Y} {k : W ⟶ Y}
    (h : f ≫ g = k) (l : Y ⟶ Z) : k ≫ l = f ≫ g ≫ l :=
  (post_eq h.symm l).trans (Category.assoc f g l)
theorem transport_paste (left : A ⟶ B) (step : B ⟶ D) (last : D ⟶ E)
    (lead : A ⟶ F) (oldPoint : F ⟶ D) (align : F ⟶ G) (fresh : H ≅ G)
    (retag : H ⟶ I) (chart : I ⟶ E) (newPoint : G ⟶ J) (middle : D ⟶ J) (finish : J ⟶ E)
    (hf : retag ≫ chart = fresh.hom ≫ newPoint ≫ finish)
    (ho : left ≫ step = lead ≫ oldPoint)
    (hm : align ≫ newPoint = oldPoint ≫ middle)
    (hc : middle ≫ finish = last) :
    left ≫ step ≫ last = lead ≫ align ≫ fresh.inv ≫ retag ≫ chart := by
  calc
    left ≫ step ≫ last = lead ≫ oldPoint ≫ last := by
      simpa only [Category.assoc] using congrArg (fun m => m ≫ last) ho
    _ = lead ≫ oldPoint ≫ middle ≫ finish := by rw [hc]
    _ = lead ≫ align ≫ newPoint ≫ finish := by
      simpa only [Category.assoc] using congrArg (fun m => lead ≫ m ≫ finish) hm.symm
    _ = _ := by
      rw [hf]
      simp only [← Category.assoc, Iso.inv_hom_id, Category.comp_id]
end SquareKit.Cubical.Presheaf.RecoveryWholeIso

end WholeTransportPasting

section FourSquareCancellation
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryWholeFields
open CategoryTheory
universe u v
variable {C : Type u} [Category.{v} C] {A B D E F G H I : C}
theorem four_square (f : A ⟶ B) (g : D ⟶ E) (h : F ⟶ G) (k : H ⟶ I)
    (i₀ : A ≅ D) (j₀ : B ⟶ E) (i₁ : A ⟶ F) (j₁ : B ⟶ G)
    (i₂ : D ⟶ H) (j₂ : E ⟶ I) (i₃ : F ⟶ H) (j₃ : G ⟶ I)
    (h₀ : f ≫ j₀ = i₀.hom ≫ g) (h₁ : f ≫ j₁ = i₁ ≫ h)
    (h₂ : g ≫ j₂ = i₂ ≫ k) (h₃ : h ≫ j₃ = i₃ ≫ k)
    (hc : j₀ ≫ j₂ = j₁ ≫ j₃) : (i₀.inv ≫ i₁ ≫ i₃) ≫ k = i₂ ≫ k := by
  apply (cancel_epi i₀.hom).1
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  calc
    (i₁ ≫ i₃) ≫ k = (i₁ ≫ h) ≫ j₃ := by simp only [Category.assoc, h₃]
    _ = (f ≫ j₁) ≫ j₃ := by rw [h₁]
    _ = (f ≫ j₀) ≫ j₂ := by rw [Category.assoc, ← hc, ← Category.assoc]
    _ = (i₀.hom ≫ g) ≫ j₂ := by rw [h₀]
    _ = (i₀.hom ≫ i₂) ≫ k := by rw [Category.assoc, h₂, ← Category.assoc]
end SquareKit.Cubical.Presheaf.RecoveryWholeFields

end FourSquareCancellation

section IdentityOutputChart
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem output_chart_from_transport
    (hc : Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (identityWholeChart a s).hom ≫
      (nativeWholeComparison a s σ).hom =
    (wholeAtPoint a s σ).hom ≫ (identityWholeChart (σ ≫ a) (s.reindex σ)).hom) :
    outputChartMap a s σ = (nativeComparison a s σ).hom := by
  apply cancel_map (identitySource .carrier (σ ≫ a) (s.reindex σ)) (identityTarget .carrier (σ ≫ a))
    (selectedPath (σ ≫ a) (s.reindex σ))
  have h0 := congrArg (Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements) (identity_square a s)
  simp only [Functor.whiskerLeft_comp] at h0
  exact four_square _ _ _ _
    (Functor.isoWhiskerLeft (liftSub (liftedDecode a) σ).mapElements (identityChart a s))
    _ _ _ _ _ _ _ h0 (point_square a s σ) (native_square a s σ)
    (identity_square (σ ≫ a) (s.reindex σ)) hc
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityOutputChart

section IdentityWholeIsoData
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
noncomputable def oldPointIso := homogeneousReindexIso
  (objects .carrier (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
  ((sourceObject .carrier a s).reindex (oldFields a σ)) ((targetObject .carrier a).reindex (oldFields a σ))
  (RecoverySourceSeed.pointFields a σ)
noncomputable def newPointIso := homogeneousReindexIso
  (objects .carrier (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
  ((sourceObject .carrier (σ ≫ a) (s.reindex σ)).reindex (newFields a σ))
  ((targetObject .carrier (σ ≫ a)).reindex (newFields a σ)) (RecoverySourceSeed.pointFields a σ)
noncomputable def middleCast := eqToHom (congrArg₂
  (homogeneousPath (reindex (objects .carrier (total (reindex (targetData .carrier a) (RecoverySIPData.oldSub a σ))))
    (RecoverySourceSeed.pointFields a σ)))
  (congrArg (fun z => z.reindex (RecoverySourceSeed.pointFields a σ)) (sourceObject_eq a σ s))
  (congrArg (fun z => z.reindex (RecoverySourceSeed.pointFields a σ)) (targetObject_eq a σ)))
noncomputable def finalCast := eqToHom (congrArg
  (fun ρ => homogeneousPath (reindex (objects .carrier (total (targetData .carrier (σ ≫ a)))) ρ)
    ((sourceObject .carrier (σ ≫ a) (s.reindex σ)).reindex ρ)
    ((targetObject .carrier (σ ≫ a)).reindex ρ)) (RecoverySourceSeed.new_point_fields a σ))

theorem old_comp :
    Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (identityWholeChart a s).hom ≫
      (homogeneousReindexIso (objects .carrier _) (identitySource .carrier a s) (identityTarget .carrier a)
        (liftSub (liftedDecode a) σ)).hom =
    Functor.whiskerLeft (RecoverySourceSeed.pointFields a σ).mapElements (RecoveryActualWhole.oldWholeIso a σ s).hom ≫
      (oldPointIso a s σ).hom := by
  have h0 := RecoveryWholeComposition.reindex_comp (objects .carrier _)
    (sourceObject .carrier a s) (targetObject .carrier a)
    (identityFieldBase .carrier a) (liftSub (liftedDecode a) σ)
  have h1 := RecoveryWholeComposition.reindex_comp (objects .carrier _)
    (sourceObject .carrier a s) (targetObject .carrier a) (oldFields a σ) (RecoverySourceSeed.pointFields a σ)
  exact h0.trans h1.symm

theorem middle_square :
    Functor.whiskerLeft (RecoverySourceSeed.pointFields a σ).mapElements (RecoveryActualWhole.wholeAlignment a σ s).hom ≫
      (newPointIso a s σ).hom = (oldPointIso a s σ).hom ≫ middleCast a s σ :=
  RecoveryWholeIso.endpoints _ _ _ _ (sourceObject_eq a σ s) (targetObject_eq a σ) (RecoverySourceSeed.pointFields a σ)

end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityWholeIsoData

section IdentityWholeCastComp
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem cast_comp : middleCast a s σ ≫ finalCast a s σ =
    eqToHom (congrArg₂ (homogeneousPath (objects .carrier _))
      (RecoverySourceSeed.identitySource_reindex a s σ) (RecoverySourceSeed.identityTarget_reindex a σ)) := by
  exact eqToHom_trans _ _
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityWholeCastComp

section IdentityNewComposition
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem new_comp :
    Functor.whiskerLeft (RecoverySourceSeed.pointFields a σ).mapElements (RecoveryActualWhole.newWholeIso a σ s).hom ≫
      (newPointIso a s σ).hom =
    (homogeneousReindexIso (objects .carrier _) (sourceObject .carrier (σ ≫ a) (s.reindex σ))
      (targetObject .carrier (σ ≫ a)) (RecoverySourceSeed.pointFields a σ ≫ newFields a σ)).hom :=
  RecoveryWholeComposition.reindex_comp (objects .carrier _)
    (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))
    (newFields a σ) (RecoverySourceSeed.pointFields a σ)
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityNewComposition

section IdentityFinalSquareStages
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
set_option linter.defProp false in
noncomputable def finalContext := RecoveryWholeIso.contexts
  (sourceObject .carrier (σ ≫ a) (s.reindex σ)) (targetObject .carrier (σ ≫ a))
  _ _ (RecoverySourceSeed.new_point_fields a σ)
set_option linter.defProp false in
noncomputable def finalComposition := new_comp a s σ
set_option linter.defProp false in
noncomputable def finalPost := RecoveryWholeIso.post_reverse (finalComposition a s σ) (finalCast a s σ)
set_option linter.defProp false in
noncomputable def finalPasted := (finalContext a s σ).trans (finalPost a s σ)
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityFinalSquareStages

section IdentityWholePasted
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
attribute [local irreducible] homogeneousReindexIso
set_option linter.defProp false in
noncomputable def wholePasted := RecoveryWholeIso.transport_paste _ _ _ _ _ _
  (Functor.isoWhiskerLeft (RecoverySourceSeed.pointFields a σ).mapElements (RecoveryActualWhole.newWholeIso a σ s))
  _ _ _ _ _ (finalPasted a s σ) (old_comp a s σ) (middle_square a s σ) (cast_comp a s σ)
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityWholePasted

section IdentityWholeTransportFinal
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields RecoveryPointedFields RecoveryWholeFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem transport_square :
    Functor.whiskerLeft (liftSub (liftedDecode a) σ).mapElements (identityWholeChart a s).hom ≫
      (nativeWholeComparison a s σ).hom =
    (wholeAtPoint a s σ).hom ≫ (identityWholeChart (σ ≫ a) (s.reindex σ)).hom := by
  have h := wholePasted a s σ
  simp only [nativeWholeComparison, Iso.trans_hom, wholeAtPoint, RecoveryActualWhole.wholeIso,
    Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_comp,
    Category.assoc, identityWholeChart, eqToIso.hom, identitySource, identityTarget] at h ⊢
  exact h
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityWholeTransportFinal

section IdentityOutputChartFinal
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryIdentityWhole
open CategoryTheory EquivalenceFamilies SmallUniverse SmallUniverse.NativeUnivalence
open StructureIdentity.Native StructureIdentity.Native.SIP StructuredIdentity StructuredIdentity.UaComparison
open RecoveryIdentityFields
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u}) (s : Term (liftedDecode a)) (σ : Δ ⟶ Γ)
theorem output_chart : outputChartMap a s σ = (nativeComparison a s σ).hom :=
  output_chart_from_transport a s σ (transport_square a s σ)
end SquareKit.Cubical.Presheaf.RecoveryIdentityWhole

end IdentityOutputChartFinal
