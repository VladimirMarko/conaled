import SquareKit.OriginalSiteStackificationComposite
import SquareKit.OriginalSiteStackificationPointwise
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.LeftExact
import SquareKit.OriginalSiteStackificationReflection
import SquareKit.HomwisePrestackification.Universal

/-! Full mapping reflection for the actual composite correction-and-completion unit. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.OriginalSiteStackificationComposite
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
universe u v r w
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type (max u v r))]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type (max u v r))]
variable (F Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w}) [Q.IsStack J]

/-- Both full reflections compose using the native associator on all modifications. -/
def compositeReflection : (completion.{u,v,r,w} J F ⟶ Q) ≌ (F ⟶ Q) :=
  (OriginalSiteStackification.universalEquivalence.{u,v,r,w} J
    (P := HomwisePrestackification.prestackify J F) (Q := Q)).trans
    (HomwisePrestackification.universalEquivalence J F Q)

/-- Its forward functor is precomposition by the actual composite unit, up to the associator. -/
def compositeReflectionUnit :
    Bicategory.precomp Q (unit.{u,v,r,w} J F) ≅
      (compositeReflection.{u,v,r,w} J F Q).functor :=
  Bicategory.associatorNatIsoRight (HomwisePrestackification.unit J F)
    (OriginalSiteStackification.unit.{u,v,r,w} J (HomwisePrestackification.prestackify J F)) Q

instance unitPrecomp_isEquivalence :
    (Bicategory.precomp Q (unit.{u,v,r,w} J F)).IsEquivalence :=
  Functor.isEquivalence_of_iso (compositeReflectionUnit.{u,v,r,w} J F Q).symm

/-- The actual composite unit reflects full strong-transformation/modification categories. -/
def universalEquivalence : (completion.{u,v,r,w} J F ⟶ Q) ≌ (F ⟶ Q) :=
  (Bicategory.precomp Q (unit.{u,v,r,w} J F)).asEquivalence

@[simp] theorem universalEquivalence_functor :
    (universalEquivalence.{u,v,r,w} J F Q).functor =
      Bicategory.precomp Q (unit.{u,v,r,w} J F) := rfl

end SquareKit.OriginalSiteStackificationComposite

namespace SquareKit.OriginalSiteStackificationComposite
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory
universe a b u v r w
variable {C : Type u} [Category.{v} C]
variable {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}}

/-- Universe enlargement retains every native modification. -/
def liftModification {α β : F ⟶ G} (Γ : α ⟶ β) :
    liftStrong.{a,b} α ⟶ liftStrong.{a,b} β :=
  ⟨{ app X := (liftNatTrans (Γ.as.app X)).toCatHom₂
     naturality {X Y} k := by
       ext z
       apply ULift.ext
       have h := congrArg (fun φ => φ.toNatTrans.app (ULift.down (ULiftHom.objDown.{max w b,a} z))) (Γ.as.naturality k)
       simp [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
         liftStrong, liftCat, liftNatTrans, liftCompIso, liftFunctor, liftEquivalence,
         ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
         ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor]
       apply ULift.ext
       simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] using! h }⟩

/-- The full mapping-category functor induced by coherent universe enlargement. -/
def liftMappingFunctor : (F ⟶ G) ⥤ (liftInput.{a,b} F ⟶ liftInput.{a,b} G) where
  obj := liftStrong
  map := liftModification
  map_id α := by ext X z; rfl
  map_comp Γ Δ := by ext X z; rfl

/-- A transformation between lifted fibers can be read in the original fibers. -/
def lowerFunctor (α : liftInput.{a,b} F ⟶ liftInput.{a,b} G) (X : LocallyDiscrete Cᵒᵖ) :
    F.obj X ⥤ G.obj X :=
  (liftEquivalence.{a,b} (F.obj X)).functor ⋙ (α.app X).toFunctor ⋙
    (liftEquivalence.{a,b} (G.obj X)).inverse

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original substitution comparison is obtained by lowering its actual components. -/
def lowerComparison (α : liftInput.{a,b} F ⟶ liftInput.{a,b} G)
    {X Y : LocallyDiscrete Cᵒᵖ} (k : X ⟶ Y) :
    (F.map k).toFunctor ⋙ lowerFunctor α Y ≅ lowerFunctor α X ⋙ (G.map k).toFunctor :=
  NatIso.ofComponents (fun x =>
    (liftEquivalence.{a,b} (G.obj Y)).inverse.mapIso
      ((Cat.Hom.toNatIso (α.naturality k)).app
        ((liftEquivalence.{a,b} (F.obj X)).functor.obj x))) (by
    intro x y f
    have h := (α.naturality k).hom.toNatTrans.naturality
      ((liftEquivalence.{a,b} (F.obj X)).functor.map f)
    exact congrArg ULift.down h)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Lowering between lifted fibers retains the full strong substitution coherence. -/
def lowerStrong (α : liftInput.{a,b} F ⟶ liftInput.{a,b} G) : F ⟶ G where
  app X := (lowerFunctor α X).toCatHom
  naturality k := Cat.Hom.isoMk (lowerComparison α k)
  naturality_naturality {X Y f g} η := by
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id X := by
    ext x
    have h := congrArg (fun φ => φ.toNatTrans.app
      ((liftEquivalence.{a,b} (F.obj X)).functor.obj x)) (α.naturality_id X)
    simp [liftCat, liftFunctor, liftNatTrans,
      liftIdIso, liftCompIso, liftEquivalence, ULiftHomULiftCategory.equiv,
      ULiftHom.equiv, ULift.equivalence, ULiftHom.up, ULiftHom.down,
      ULift.upFunctor, ULift.downFunctor, Pseudofunctor.comp, PrelaxFunctor.comp,
      PrelaxFunctorStruct.comp] at h
    have hh := congrArg ULift.down h
    simp [lowerComparison, lowerFunctor, liftEquivalence,
      ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
      ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor]
    exact hh
  naturality_comp {X Y Z} f g := by
    ext x
    have h := congrArg (fun φ => φ.toNatTrans.app
      ((liftEquivalence.{a,b} (F.obj X)).functor.obj x)) (α.naturality_comp f g)
    simp [liftCat, liftFunctor, liftNatTrans,
      liftIdIso, liftCompIso, liftEquivalence, ULiftHomULiftCategory.equiv,
      ULiftHom.equiv, ULift.equivalence, ULiftHom.up, ULiftHom.down,
      ULift.upFunctor, ULift.downFunctor, Pseudofunctor.comp, PrelaxFunctor.comp,
      PrelaxFunctorStruct.comp] at h
    have hh := congrArg ULift.down h
    simp [lowerComparison, lowerFunctor, liftEquivalence,
      ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
      ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor]
    exact hh

/-- Lowering also retains arbitrary, possibly noninvertible, modifications. -/
def lowerModification {α β : liftInput.{a,b} F ⟶ liftInput.{a,b} G} (Γ : α ⟶ β) :
    lowerStrong α ⟶ lowerStrong β :=
  ⟨{ app X := NatTrans.toCatHom₂
       { app x := ((Γ.as.app X).toNatTrans.app
           ((liftEquivalence.{a,b} (F.obj X)).functor.obj x)).down
         naturality {x y} f := by
           exact congrArg ULift.down ((Γ.as.app X).toNatTrans.naturality
             ((liftEquivalence.{a,b} (F.obj X)).functor.map f)) }
     naturality {X Y} k := by
       ext x
       have h := congrArg (fun φ => φ.toNatTrans.app
         ((liftEquivalence.{a,b} (F.obj X)).functor.obj x)) (Γ.as.naturality k)
       have hh := congrArg ULift.down h
       simp [lowerStrong, lowerComparison, lowerFunctor, liftCat,
         liftFunctor, liftEquivalence, ULiftHomULiftCategory.equiv, ULiftHom.equiv,
         ULift.equivalence, ULiftHom.up, ULiftHom.down, ULift.upFunctor,
         ULift.downFunctor, Pseudofunctor.comp, PrelaxFunctor.comp,
         PrelaxFunctorStruct.comp]
       exact hh }⟩

/-- Lowering is a functor on the full native mapping categories. -/
def lowerMappingFunctor : (liftInput.{a,b} F ⟶ liftInput.{a,b} G) ⥤ (F ⟶ G) where
  obj := lowerStrong
  map := lowerModification
  map_id α := by ext X x; rfl
  map_comp Γ Δ := by ext X x; rfl

/-- Lowering after lifting recovers the original strong transformation. -/
def lowerLiftIso (α : F ⟶ G) : lowerStrong (liftStrong.{a,b} α) ≅ α :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro X Y k
    ext x
    simp [lowerStrong, lowerComparison, lowerFunctor, liftStrong, liftCat,
      liftNatTrans, liftCompIso, liftFunctor, liftEquivalence,
      ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
      ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor])

/-- Lifting after lowering recovers every strong transformation between enlarged fibers. -/
def liftLowerIso (α : liftInput.{a,b} F ⟶ liftInput.{a,b} G) :
    liftStrong (lowerStrong α) ≅ α :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro X Y k
    ext x
    simp [lowerStrong, lowerComparison, lowerFunctor, liftStrong, liftCat,
      liftNatTrans, liftCompIso, liftFunctor, liftEquivalence,
      ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
      ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor]
    rfl)

/-- Coherent enlargement changes no strong transformations or modifications. -/
def liftMappingEquivalence : (F ⟶ G) ≌ (liftInput.{a,b} F ⟶ liftInput.{a,b} G) where
  functor := liftMappingFunctor
  inverse := lowerMappingFunctor
  unitIso := NatIso.ofComponents (fun α => (lowerLiftIso α).symm) (by
    intro α β Γ
    ext X x
    simp [lowerLiftIso, lowerMappingFunctor, liftMappingFunctor,
      lowerModification, liftModification]
    change (Γ.as.app X).toNatTrans.app x ≫ 𝟙 _ = 𝟙 _ ≫ (Γ.as.app X).toNatTrans.app x
    simp)
  counitIso := NatIso.ofComponents liftLowerIso (by
    intro α β Γ
    ext X x
    simp [liftLowerIso, lowerMappingFunctor, liftMappingFunctor,
      lowerModification, liftModification]
    rfl)
  functor_unitIso_comp α := by
    ext X x
    simp [liftMappingFunctor, liftModification, lowerLiftIso, liftLowerIso]
    change (𝟙 _) ≫ (𝟙 _) = 𝟙 _
    simp

/-- Lifting preserves composition of strong transformations up to its actual identity comparison. -/
def liftStrongCompIso {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}}
    (α : F ⟶ G) (β : G ⟶ H) : liftStrong.{a,b} (α ≫ β) ≅ liftStrong α ≫ liftStrong β :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro X Y k
    ext x
    simp [liftStrong, liftCat, liftFunctor, liftNatTrans, liftCompIso,
      liftEquivalence, ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
      ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor]
    apply ULift.ext
    change (β.app Y).toFunctor.map (𝟙 _) ≫
      (β.app Y).toFunctor.map ((α.naturality k).hom.toNatTrans.app
        (ULift.down (ULiftHom.objDown.{max w b,a} x))) ≫
      (β.app Y).toFunctor.map (𝟙 _) ≫
      (β.naturality k).hom.toNatTrans.app ((α.app X).toFunctor.obj
        (ULift.down (ULiftHom.objDown.{max w b,a} x))) = _
    simp)

/-- Precomposition by a lifted transformation agrees with lowering, original precomposition, and lifting. -/
def liftPrecompIso {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}} (η : F ⟶ G) :
    Bicategory.precomp (liftInput.{a,b} H) (liftStrong η) ≅
      lowerMappingFunctor ⋙ Bicategory.precomp H η ⋙ liftMappingFunctor :=
  NatIso.ofComponents (fun α =>
    (liftStrongCompIso η (lowerStrong α) ≪≫
      whiskerLeftIso (liftStrong η) (liftLowerIso α)).symm) (by
    intro α β Γ
    ext X x
    simp [liftStrongCompIso, liftLowerIso, liftMappingFunctor, lowerMappingFunctor,
      liftModification, lowerModification, liftNatTrans, liftStrong, lowerStrong, lowerFunctor,
      liftFunctor, liftEquivalence, ULiftHomULiftCategory.equiv, ULiftHom.equiv,
      ULift.equivalence, ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor]
    apply ULift.ext
    change _ ≫ (𝟙 _) = (𝟙 _) ≫ _
    simp only [Category.comp_id, Category.id_comp])

/-- An original full mapping reflection remains a full mapping reflection after coherent enlargement. -/
instance liftedPrecomp_isEquivalence {H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}}
    (η : F ⟶ G) [(Bicategory.precomp H η).IsEquivalence] :
    (Bicategory.precomp (liftInput.{a,b} H) (liftStrong η)).IsEquivalence := by
  let : (lowerMappingFunctor.{a,b} (F := G) (G := H)).IsEquivalence :=
    inferInstanceAs ((liftMappingEquivalence.{a,b} (F := G) (G := H)).inverse.IsEquivalence)
  let : (liftMappingFunctor.{a,b} (F := F) (G := H)).IsEquivalence :=
    inferInstanceAs ((liftMappingEquivalence.{a,b} (F := F) (G := H)).functor.IsEquivalence)
  exact Functor.isEquivalence_of_iso (liftPrecompIso.{a,b} (H := H) η).symm

open Pseudofunctor.LocallyDiscreteOpToCat

/-- Lowering commutes with the actual restriction of arrows. -/
theorem lift_pullHom_down {X₁ X₂ Y Y' : C}
    {M : (liftInput.{a,b} G).obj (.mk (op X₁))}
    {N : (liftInput.{a,b} G).obj (.mk (op X₂))}
    {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (h : ((liftInput.{a,b} G).map f₁.op.toLoc).toFunctor.obj M ⟶
      ((liftInput.{a,b} G).map f₂.op.toLoc).toFunctor.obj N)
    (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) :
    (pullHom h g gf₁ gf₂ h₁ h₂).down =
      pullHom (F := G) h.down g gf₁ gf₂ h₁ h₂ := by
  subst gf₁ gf₂
  simp [pullHom, liftCat, liftFunctor, liftNatTrans,
    liftCompIso, liftEquivalence, ULiftHomULiftCategory.equiv, ULiftHom.equiv,
    ULift.equivalence, ULiftHom.up, ULiftHom.down, ULift.upFunctor,
    ULift.downFunctor, Pseudofunctor.mapComp', Pseudofunctor.comp,
    PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
  rfl

universe t
variable {I : Type t} {X : I → C} {U : C} (f : ∀ i, X i ⟶ U)

/-- Every native arbitrary-family descent datum lowers to the original fibers. -/
def lowerData (D : (liftInput.{a,b} G).DescentData f) : G.DescentData f where
  obj i := ULift.down (ULiftHom.objDown.{max w b,a} (D.obj i))
  hom _ q _ _ f₁ f₂ h₁ h₂ := (D.hom q f₁ f₂ h₁ h₂).down
  pullHom_hom _ _ g q q' hq _ _ f₁ f₂ h₁ h₂ gf₁ gf₂ hg₁ hg₂ := by
    exact (lift_pullHom_down (D.hom q f₁ f₂ h₁ h₂) g gf₁ gf₂ hg₁ hg₂).symm.trans
      (congrArg ULift.down (D.pullHom_hom g q q' hq f₁ f₂ h₁ h₂ gf₁ gf₂ hg₁ hg₂))
  hom_self _ q i g hg := congrArg ULift.down (D.hom_self q g hg)
  hom_comp _ q _ _ _ f₁ f₂ f₃ h₁ h₂ h₃ :=
    congrArg ULift.down (D.hom_comp q f₁ f₂ f₃ h₁ h₂ h₃)

/-- Effectiveness in the original fiber lifts to effectiveness of the original enlarged datum. -/
def liftEffectiveness (D : (liftInput.{a,b} G).DescentData f) (q : G.obj (.mk (op U)))
    (e : (G.toDescentData f).obj q ≅ lowerData f D) :
    ((liftInput.{a,b} G).toDescentData f).obj
      ((liftEquivalence.{a,b} (G.obj (.mk (op U)))).functor.obj q) ≅ D :=
  Pseudofunctor.DescentData.isoMk (fun i =>
    { hom := ⟨e.hom.hom i⟩
      inv := ⟨e.inv.hom i⟩
      hom_inv_id := by
        apply ULift.ext
        exact congrArg (fun z => z.hom i) e.hom_inv_id
      inv_hom_id := by
        apply ULift.ext
        exact congrArg (fun z => z.hom i) e.inv_hom_id }) (by
    intro Y q' i₁ i₂ f₁ f₂ h₁ h₂
    apply ULift.ext
    have h := e.hom.comm q' f₁ f₂ h₁ h₂
    change (G.map f₁.op.toLoc).toFunctor.map (e.hom.hom i₁) ≫
      (D.hom q' f₁ f₂ h₁ h₂).down = _
    convert! h using 1
    congr 1
    simp [Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj,
      liftCat, liftFunctor, liftNatTrans, liftCompIso, liftEquivalence,
      ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
      ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor,
      Pseudofunctor.mapComp', Pseudofunctor.comp, PrelaxFunctor.comp,
      PrelaxFunctorStruct.comp]
    apply ULift.ext
    rfl)

/-- Coherent universe enlargement preserves ordinary arbitrary-cover stack descent. -/
instance lift_isStack (J : GrothendieckTopology C) [G.IsStack J] :
    (liftInput.{a,b} G).IsStack J where
  toIsPrestack := inferInstance
  essSurj_of_sieve R hR :=
    { mem_essImage D := by
        have := G.isEquivalence_toDescentData (J := J)
          (fun i : R.arrows.category => i.obj.hom)
          (by simpa only [Sieve.ofArrows_category] using hR)
        let E := (G.toDescentData (fun i : R.arrows.category => i.obj.hom)).asEquivalence
        let d := lowerData (fun i : R.arrows.category => i.obj.hom) D
        exact ⟨(liftEquivalence.{a,b} (G.obj _)).functor.obj (E.inverse.obj d),
          ⟨liftEffectiveness _ D (E.inverse.obj d) (E.counitIso.app d)⟩⟩ }

section OriginalReflection
variable (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}) [G.IsStack J]

/-- The actual original-universe composite unit has the full mapping-category universal property. -/
instance originalUnitPrecomp_isEquivalence :
    (Bicategory.precomp (enlargedInput G) (originalUnit J F)).IsEquivalence := by
  have := lift_isStack.{max u v,max u v r} (G := G) J
  have h₁ : (Bicategory.precomp (enlargedInput G)
      (OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F))).IsEquivalence :=
    OriginalSiteStackification.unitPrecomp_isEquivalence.{u,v,r,w} J
      (P := enlargedPrestack J F) (Q := enlargedInput G)
  have h₂ : (Bicategory.precomp (enlargedInput G)
      (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))).IsEquivalence :=
    liftedPrecomp_isEquivalence.{max u v,max u v r}
      (H := G) (HomwisePrestackification.unit J F)
  have hcomp : ((Bicategory.precomp (enlargedInput G)
      (OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F))) ⋙
    Bicategory.precomp (enlargedInput G)
      (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))).IsEquivalence :=
    inferInstance
  let e : Bicategory.precomp (enlargedInput G) (originalUnit J F) ≅
      (Bicategory.precomp (enlargedInput G)
        (OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F))) ⋙
      Bicategory.precomp (enlargedInput G)
        (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F)) :=
    Bicategory.associatorNatIsoRight
      (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))
      (OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F))
      (enlargedInput G)
  exact Functor.isEquivalence_of_iso e.symm

/-- Precomposition is the actual native functor, with no enlarged sheafification premise. -/
def originalLiftedTargetEquivalence :
    (originalCompletion J F ⟶ enlargedInput G) ≌ (enlargedInput F ⟶ enlargedInput G) :=
  (Bicategory.precomp (enlargedInput G) (originalUnit J F)).asEquivalence

@[simp] theorem originalLiftedTargetEquivalence_functor :
    (originalLiftedTargetEquivalence J F G).functor =
      Bicategory.precomp (enlargedInput G) (originalUnit J F) := rfl

/-- The full original mapping category is recovered through the explicit universe equivalence. -/
def originalMappingEquivalence : (originalCompletion J F ⟶ enlargedInput G) ≌ (F ⟶ G) :=
  (originalLiftedTargetEquivalence J F G).trans
    (liftMappingEquivalence.{max u v,max u v r} (F := F) (G := G)).symm

end OriginalReflection

end SquareKit.OriginalSiteStackificationComposite

namespace SquareKit.OriginalSiteStackificationComposite
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open HomwisePrestackification StackDescentTransformation
attribute [local instance] uliftCategory
universe u v r w
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w})

section EnlargedCorrection
variable [∀ X : C, HasSheafify (J.over X) (Type (max u v r))]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type (max u v r))]

/-- Compare large-universe correction with the coherently lifted original correction. -/
def correctionComparison : prestackify J (enlargedInput F) ⟶ enlargedPrestack J F :=
  HomwisePrestackification.extension.{u,v,max u v r,max u v r w} J (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))

local instance liftedUnitInjective {X : C} (M N : (enlargedInput F).obj (.mk (op X))) :
    Presheaf.IsLocallyInjective (J.over X)
      (sliceMap (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F)) M N) :=
  lift_sliceMap_locallyInjective.{max u v,max u v r,r,w,u,v} F J
    (HomwisePrestackification.unit J F)
    ((liftEquivalence.{max u v,max u v r} (F.obj (.mk (op X)))).inverse.obj M)
    ((liftEquivalence.{max u v,max u v r} (F.obj (.mk (op X)))).inverse.obj N)
local instance liftedUnitSurjective {X : C} (M N : (enlargedInput F).obj (.mk (op X))) :
    Presheaf.IsLocallySurjective (J.over X)
      (sliceMap (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F)) M N) :=
  lift_sliceMap_locallySurjective.{max u v,max u v r,r,w,u,v} F J
    (HomwisePrestackification.unit J F)
    ((liftEquivalence.{max u v,max u v r} (F.obj (.mk (op X)))).inverse.obj M)
    ((liftEquivalence.{max u v,max u v r} (F.obj (.mk (op X)))).inverse.obj N)

/-- Actual local bijectivity recovers every corrected arrow. -/
def correctionComparisonFullyFaithful (X : C) :
    ((correctionComparison J F).app (.mk (op X))).toFunctor.FullyFaithful where
  preimage {M N} := (extensionHomEquiv J
    (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F)) M.obj N.obj).symm
  map_preimage f := (extensionHomEquiv.{u,v,max u v r,max u v r w} J
    (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F)) _ _).apply_symm_apply f
  preimage_map f := (extensionHomEquiv.{u,v,max u v r,max u v r w} J
    (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F)) _ _).symm_apply_apply f

instance correctionComparison_isEquivalence (X : LocallyDiscrete Cᵒᵖ) :
    ((correctionComparison J F).app X).toFunctor.IsEquivalence := by
  have := (correctionComparisonFullyFaithful J F X.as.unop).full
  have := (correctionComparisonFullyFaithful J F X.as.unop).faithful
  have : ((correctionComparison J F).app X).toFunctor.EssSurj :=
    ⟨fun M => ⟨ofObj J (enlargedInput F)
      ((liftEquivalence.{max u v,max u v r} (F.obj X)).functor.obj
        ((liftEquivalence.{max u v,max u v r} ((prestackify J F).obj X)).inverse.obj M).obj),
      ⟨Iso.refl _⟩⟩⟩
  exact {}

variable (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r,max u v r w}) [Q.IsStack J]

instance liftedOriginalUnitPrecomp_isEquivalence :
    (Bicategory.precomp Q
      (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))).IsEquivalence := by
  have : (Bicategory.precomp Q (correctionComparison J F)).IsEquivalence :=
    pointwisePrecomp_isEquivalence _ Q
  have : (Bicategory.precomp Q (HomwisePrestackification.unit J (enlargedInput F))).IsEquivalence :=
    HomwisePrestackification.precomp_isEquivalence J (enlargedInput F) Q
  let e : Bicategory.precomp Q
      (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F)) ≅
      Bicategory.precomp Q (correctionComparison J F) ⋙
        Bicategory.precomp Q (HomwisePrestackification.unit J (enlargedInput F)) :=
    (Bicategory.precomposing (enlargedInput F) (enlargedPrestack J F) Q).mapIso
      (HomwisePrestackification.extensionRecovery J
        (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))).symm ≪≫
    Bicategory.associatorNatIsoRight (HomwisePrestackification.unit J (enlargedInput F))
      (correctionComparison J F) Q
  exact Functor.isEquivalence_of_iso e.symm

instance arbitraryOriginalUnitPrecomp_isEquivalence :
    (Bicategory.precomp Q (originalUnit J F)).IsEquivalence := by
  have : (Bicategory.precomp Q
      (OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F))).IsEquivalence :=
    OriginalSiteStackification.unitPrecomp_isEquivalence.{u,v,r,w} J
      (P := enlargedPrestack J F) (Q := Q)
  have : (Bicategory.precomp Q
      (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))).IsEquivalence :=
    liftedOriginalUnitPrecomp_isEquivalence J F Q
  let e : Bicategory.precomp Q (originalUnit J F) ≅
      Bicategory.precomp Q (OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F)) ⋙
        Bicategory.precomp Q (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F)) :=
    Bicategory.associatorNatIsoRight
      (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))
      (OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F)) Q
  exact Functor.isEquivalence_of_iso e.symm
end EnlargedCorrection

variable (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r,max u v r w}) [Q.IsStack J]

/-- The original unit reflects every stack target without an enlarged sheafification premise. -/
theorem originalAllTargetsPrecomp_isEquivalence :
    (Bicategory.precomp Q (originalUnit J F)).IsEquivalence := by
  have : ∀ X : C, HasSheafify (J.over X) (Type (max u v r)) := fun X =>
    hasSheafifyEssentiallySmallSite.{v,max u v r,max u v,(max u v r)+1,max u v r}
      (J.over X) (Type (max u v r))
  have : ∀ X : C, (J.over X).WEqualsLocallyBijective (Type (max u v r)) := fun X =>
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{v,max u v r,max u v,(max u v r)+1,max u v r}
      (J.over X) (A := Type (max u v r))
  exact arbitraryOriginalUnitPrecomp_isEquivalence J F Q

/-- Full strong transformations and all modifications reflect along the actual original unit. -/
def originalUniversalEquivalence :
    (originalCompletion J F ⟶ Q) ≌ (enlargedInput F ⟶ Q) := by
  have := originalAllTargetsPrecomp_isEquivalence J F Q
  exact (Bicategory.precomp Q (originalUnit J F)).asEquivalence

@[simp] theorem originalUniversalEquivalence_functor :
    (originalUniversalEquivalence J F Q).functor =
      Bicategory.precomp Q (originalUnit J F) := rfl

end SquareKit.OriginalSiteStackificationComposite

namespace SquareKit.OriginalSiteStackificationComposite
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
universe u v r w
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}) [F.IsStack J]
/-- Already-stack recovery is derived from the full actual-unit reflection. -/
def originalRecovery : originalCompletion J F ⟶ enlargedInput F :=
  (originalUniversalEquivalence J F (enlargedInput F)).inverse.obj (𝟙 (enlargedInput F))
/-- First coherent round trip for the original composite unit. -/
def originalRecoveryUnit : originalUnit J F ≫ originalRecovery J F ≅ 𝟙 (enlargedInput F) :=
  (originalUniversalEquivalence J F (enlargedInput F)).counitIso.app (𝟙 (enlargedInput F))
/-- Second coherent round trip, reflected as a full modification. -/
def originalRecoveryCounit : originalRecovery J F ≫ originalUnit J F ≅ 𝟙 (originalCompletion J F) := by
  have := originalAllTargetsPrecomp_isEquivalence J F (originalCompletion J F)
  exact (Bicategory.precomp (originalCompletion J F) (originalUnit J F)).preimageIso
    ((α_ (originalUnit J F) (originalRecovery J F) (originalUnit J F)).symm ≪≫
      whiskerRightIso (originalRecoveryUnit J F) (originalUnit J F) ≪≫
      (λ_ (originalUnit J F)) ≪≫ (ρ_ (originalUnit J F)).symm)
end SquareKit.OriginalSiteStackificationComposite
