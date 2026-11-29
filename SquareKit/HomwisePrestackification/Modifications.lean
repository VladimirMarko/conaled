import SquareKit.HomwisePrestackification.Extension

/-! # Recovery of all native modifications -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite Bicategory
open Internal StackDescentTransformation
open scoped Pseudofunctor.StrongTrans

universe u v r w

variable {C : Type u} [Category.{v} C]

section SliceMaps

variable {F B T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}}
variable {X : C} (M N : F.obj (.mk (op X)))

theorem sliceMap_comp (α : F ⟶ B) (β : B ⟶ T) :
    sliceMap (α ≫ β) M N =
      sliceMap α M N ≫ sliceMap β ((component α X).obj M) ((component α X).obj N) := by
  ext A f
  change mapHom (α ≫ β) A.unop.hom A.unop.hom f =
    mapHom β A.unop.hom A.unop.hom (mapHom α A.unop.hom A.unop.hom f)
  simp [mapHom, comparison, component, Pseudofunctor.StrongTrans.toOplax,
    Oplax.StrongTrans.toOplax, Oplax.OplaxTrans.vcomp, Functor.map_comp, Category.assoc]

theorem sliceMap_modification {α β : F ⟶ T} (Γ : α ⟶ β) :
    sliceMap α M N ≫ rawHomMap T (𝟙 ((component α X).obj M))
        ((Γ.as.app (.mk (op X))).toNatTrans.app N) =
      sliceMap β M N ≫ rawHomMap T ((Γ.as.app (.mk (op X))).toNatTrans.app M)
        (𝟙 ((component β X).obj N)) := by
  ext A f
  change (rawHomMap T (𝟙 ((component α X).obj M))
      ((Γ.as.app (.mk (op X))).toNatTrans.app N)).app A (mapHom α A.unop.hom A.unop.hom f) =
    (rawHomMap T ((Γ.as.app (.mk (op X))).toNatTrans.app M)
      (𝟙 ((component β X).obj N))).app A (mapHom β A.unop.hom A.unop.hom f)
  rw [rawHomMap_app, rawHomMap_app]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, Category.comp_id, mapHom, Category.assoc]
  rw [← modification_naturality Γ.as A.unop.hom N,
    (Γ.as.app (.mk (op A.unop.left))).toNatTrans.naturality_assoc,
    reassoc_of% modification_naturality_inv Γ.as A.unop.hom M]

theorem rawHomMap_terminal {M' M N N' : T.obj (.mk (op X))}
    (a : M' ⟶ M) (b : N ⟶ N') (f : M ⟶ N) :
    (rawHomMap T a b).app (op (Over.mk (𝟙 X))) (T.presheafHomObjHomEquiv f) =
      T.presheafHomObjHomEquiv (a ≫ f ≫ b) := by
  rw [rawHomMap_app, homEquiv_eq_mapId, homEquiv_eq_mapId]
  simp only [Functor.map_comp]
  rfl

end SliceMaps

variable (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable {F T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w}} [T.IsPrestack J]
variable {α β : prestackify J F ⟶ T}
variable (Γ : unit J F ≫ α ⟶ unit J F ≫ β)

/-- Sheaf separatedness extends naturality beyond the global unit images. -/
theorem modification_naturality_corrected {X : C}
    {M N : F.obj (.mk (op X))} (f : ofObj J F M ⟶ ofObj J F N) :
    (component α X).map f ≫ (Γ.as.app (.mk (op X))).toNatTrans.app N =
      (Γ.as.app (.mk (op X))).toNatTrans.app M ≫ (component β X).map f := by
  have h :
      sliceMap α (ofObj J F M) (ofObj J F N) ≫
          rawHomMap T (𝟙 ((component α X).obj (ofObj J F M)))
            ((Γ.as.app (.mk (op X))).toNatTrans.app N) =
        sliceMap β (ofObj J F M) (ofObj J F N) ≫
          rawHomMap T ((Γ.as.app (.mk (op X))).toNatTrans.app M)
            (𝟙 ((component β X).obj (ofObj J F N))) := by
    apply local_hom_ext (J.over X) (sliceMap (unit J F) M N)
      (Pseudofunctor.IsPrestack.isSheaf J _ _)
    have h₀ := sliceMap_modification M N Γ
    rw [sliceMap_comp, sliceMap_comp] at h₀
    simpa only [Category.assoc] using! h₀
  have ht := congr($(h).app (op (Over.mk (𝟙 X))) ((prestackify J F).presheafHomObjHomEquiv f))
  change (rawHomMap T (𝟙 ((component α X).obj (ofObj J F M)))
      ((Γ.as.app (.mk (op X))).toNatTrans.app N)).app (op (Over.mk (𝟙 X)))
      ((sliceMap α (ofObj J F M) (ofObj J F N)).app (op (Over.mk (𝟙 X)))
        ((prestackify J F).presheafHomObjHomEquiv f)) = _ at ht
  erw [sliceMap_terminal, rawHomMap_terminal] at ht
  change _ = (rawHomMap T ((Γ.as.app (.mk (op X))).toNatTrans.app M)
      (𝟙 ((component β X).obj (ofObj J F N)))).app (op (Over.mk (𝟙 X)))
      ((sliceMap β (ofObj J F M) (ofObj J F N)).app (op (Over.mk (𝟙 X)))
        ((prestackify J F).presheafHomObjHomEquiv f)) at ht
  erw [sliceMap_terminal, rawHomMap_terminal, Category.id_comp, Category.comp_id] at ht
  exact T.presheafHomObjHomEquiv.injective ht

/-- Every modification of restricted transformations lifts with the same components. -/
def liftModification : α ⟶ β where
  as.app X := Cat.Hom₂.ofNatTrans {
    app M := (Γ.as.app X).toNatTrans.app M.obj
    naturality M N f := modification_naturality_corrected J Γ f }
  as.naturality {X Y} f := by
    ext M
    have h := modification_naturality Γ.as f.as.unop M.obj
    erw [comparison_vcomp_hom, comparison_vcomp_hom] at h
    simp [unit, unitComparison, component, comparison] at h
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
    simpa only [Category.id_comp] using! h

@[simp]
theorem liftModification_app (X : C) (M : F.obj (.mk (op X))) :
    ((liftModification J Γ).as.app (.mk (op X))).toNatTrans.app (ofObj J F M) =
      (Γ.as.app (.mk (op X))).toNatTrans.app M := rfl

@[simp]
theorem precomp_liftModification :
    (Bicategory.precomp T (unit J F)).map (liftModification J Γ) = Γ := by
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro X
  ext M
  rfl

instance precomp_faithful : (Bicategory.precomp T (unit J F)).Faithful where
  map_injective {α β} Γ Δ h := by
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro X
    ext M
    exact congrArg (fun k => (k.as.app X).toNatTrans.app M.obj) h

instance precomp_full : (Bicategory.precomp T (unit J F)).Full where
  map_surjective Γ := ⟨liftModification J Γ, precomp_liftModification J Γ⟩

end SquareKit.HomwisePrestackification
