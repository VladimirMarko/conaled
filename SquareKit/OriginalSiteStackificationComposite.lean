import SquareKit.OriginalSiteStackification
import SquareKit.OriginalSiteStackificationCompositeUniverse
import SquareKit.HomwisePrestackification.HomComparison

/-! The native composite unit and its local arrow comparison. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SquareKit.OriginalSiteStackificationComposite
open CategoryTheory Opposite Bicategory
open StackDescentTransformation HomwisePrestackification
open scoped Pseudofunctor.StrongTrans
universe u v r w
variable {C : Type u} [Category.{v} C]

section Slice
variable {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}}
variable (α : F ⟶ G) (β : G ⟶ H) {X : C} (M N : F.obj (.mk (op X)))

theorem sliceMap_comp :
    sliceMap (α ≫ β) M N = sliceMap α M N ≫
      sliceMap β ((component α X).obj M) ((component α X).obj N) := by
  ext A h
  change mapHom (Pseudofunctor.StrongTrans.vcomp α β) A.unop.hom A.unop.hom h =
    mapHom β A.unop.hom A.unop.hom (mapHom α A.unop.hom A.unop.hom h)
  unfold mapHom
  rw [comparison_vcomp_inv, comparison_vcomp_hom]
  change _ = _ ≫ (component β A.unop.left).map (_ ≫ _ ≫ _) ≫ _
  simp only [Functor.map_comp, Category.assoc]
  rfl

def sliceIso (hβ : ∀ Y : C, (component β Y).FullyFaithful)
    (a b : G.obj (.mk (op X))) :
    G.presheafHom a b ≅ H.presheafHom ((component β X).obj a) ((component β X).obj b) := by
  letI : ∀ A, IsIso ((sliceMap β a b).app A) := fun A =>
    (CategoryTheory.isIso_iff_bijective _).mpr
      ⟨mapHom_injective β hβ A.unop.hom A.unop.hom,
        fun h => ⟨preimageHom β hβ A.unop.hom A.unop.hom h,
          mapHom_preimageHom β hβ A.unop.hom A.unop.hom h⟩⟩
  letI := NatIso.isIso_of_isIso_app (sliceMap β a b)
  exact asIso (sliceMap β a b)
end Slice

section Common
variable (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type (max u v r))]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type (max u v r))]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v r, max u v r w})

abbrev completion := OriginalSiteStackification.presentationPseudofunctor.{u,v,max u v r,max u v r w} (prestackify J F) J

def unit : F ⟶ completion.{u,v,r,w} J F :=
  HomwisePrestackification.unit J F ≫
    OriginalSiteStackification.unit.{u,v,r,w} J (prestackify J F)

instance : (completion.{u,v,r,w} J F).IsStack J :=
  OriginalSiteStackification.presentationIsStack.{u,v,r,w} J (prestackify J F)

instance [∀ X : C, IsGroupoid (F.obj (.mk (op X)))] (X : C) :
    IsGroupoid ((completion.{u,v,r,w} J F).obj (.mk (op X))) :=
  inferInstanceAs (IsGroupoid (OriginalSiteStackification.Presentation (prestackify J F) J X))

variable {X : C} (M N : F.obj (.mk (op X)))

instance : Presheaf.IsLocallyInjective (J.over X) (sliceMap (unit.{u,v,r,w} J F) M N) := by
  change Presheaf.IsLocallyInjective (J.over X)
    (sliceMap (HomwisePrestackification.unit J F ≫ OriginalSiteStackification.unit.{u,v,r,w} J (prestackify J F)) M N)
  rw [sliceMap_comp]
  let e := sliceIso (OriginalSiteStackification.unit.{u,v,r,w} J (prestackify J F))
    (fun _ => OriginalSiteStackification.unitFullyFaithful (prestackify J F) J)
    (ofObj J F M) (ofObj J F N)
  change Presheaf.IsLocallyInjective (J.over X) (sliceMap (HomwisePrestackification.unit J F) M N ≫ e.hom)
  infer_instance

instance : Presheaf.IsLocallySurjective (J.over X) (sliceMap (unit.{u,v,r,w} J F) M N) := by
  change Presheaf.IsLocallySurjective (J.over X)
    (sliceMap (HomwisePrestackification.unit J F ≫ OriginalSiteStackification.unit.{u,v,r,w} J (prestackify J F)) M N)
  rw [sliceMap_comp]
  let e := sliceIso (OriginalSiteStackification.unit.{u,v,r,w} J (prestackify J F))
    (fun _ => OriginalSiteStackification.unitFullyFaithful (prestackify J F) J)
    (ofObj J F M) (ofObj J F N)
  change Presheaf.IsLocallySurjective (J.over X) (sliceMap (HomwisePrestackification.unit J F) M N ≫ e.hom)
  infer_instance

end Common

section OriginalUniverses
variable (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w})

/-- The original input, coherently embedded in the universe needed by object completion. -/
abbrev enlargedInput := liftInput.{max u v,max u v r} F

/-- Enlarge the actual homwise correction, requiring only its original sheafification assumptions. -/
abbrev enlargedPrestack := liftInput.{max u v,max u v r} (prestackify J F)

abbrev originalCompletion :=
  OriginalSiteStackification.presentationPseudofunctor.{u,v,max u v r,max u v r w}
    (enlargedPrestack J F) J

/-- The lift of the original homwise unit followed by the actual object-completion unit. -/
def originalUnit : enlargedInput F ⟶ originalCompletion J F :=
  liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F) ≫
    OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F)

instance : (originalCompletion J F).IsStack J :=
  OriginalSiteStackification.presentationIsStack.{u,v,r,w} J (enlargedPrestack J F)

instance [∀ X : C, IsGroupoid (F.obj (.mk (op X)))] (X : C) :
    IsGroupoid ((originalCompletion J F).obj (.mk (op X))) :=
  inferInstanceAs (IsGroupoid (OriginalSiteStackification.Presentation (enlargedPrestack J F) J X))

variable {X : C} (M N : F.obj (.mk (op X)))

/-- Comparison with the original input fiber, at its independent object and arrow universes. -/
def originalFiberEquivalence (X : C) :
    F.obj (.mk (op X)) ≌ (enlargedInput F).obj (.mk (op X)) :=
  liftEquivalence.{max u v,max u v r} (F.obj (.mk (op X)))

abbrev originalArrowMap :=
  sliceMap (originalUnit J F)
    ((originalFiberEquivalence F X).functor.obj M)
    ((originalFiberEquivalence F X).functor.obj N)

instance : Presheaf.IsLocallyInjective (J.over X) (originalArrowMap J F M N) := by
  change Presheaf.IsLocallyInjective (J.over X)
    (sliceMap (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F) ≫
      OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F)) _ _)
  rw [sliceMap_comp]
  let e := sliceIso (OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F))
    (fun _ => OriginalSiteStackification.unitFullyFaithful (enlargedPrestack J F) J)
    ((liftEquivalence.{max u v,max u v r} ((prestackify J F).obj (.mk (op X)))).functor.obj (ofObj J F M))
    ((liftEquivalence.{max u v,max u v r} ((prestackify J F).obj (.mk (op X)))).functor.obj (ofObj J F N))
  change Presheaf.IsLocallyInjective (J.over X)
    (sliceMap (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))
      ((liftEquivalence.{max u v,max u v r} (F.obj (.mk (op X)))).functor.obj M)
      ((liftEquivalence.{max u v,max u v r} (F.obj (.mk (op X)))).functor.obj N) ≫ e.hom)
  have := lift_sliceMap_locallyInjective.{max u v,max u v r,r,w,u,v}
    F J (HomwisePrestackification.unit J F) M N
  infer_instance

instance : Presheaf.IsLocallySurjective (J.over X) (originalArrowMap J F M N) := by
  change Presheaf.IsLocallySurjective (J.over X)
    (sliceMap (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F) ≫
      OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F)) _ _)
  rw [sliceMap_comp]
  let e := sliceIso (OriginalSiteStackification.unit.{u,v,r,w} J (enlargedPrestack J F))
    (fun _ => OriginalSiteStackification.unitFullyFaithful (enlargedPrestack J F) J)
    ((liftEquivalence.{max u v,max u v r} ((prestackify J F).obj (.mk (op X)))).functor.obj (ofObj J F M))
    ((liftEquivalence.{max u v,max u v r} ((prestackify J F).obj (.mk (op X)))).functor.obj (ofObj J F N))
  change Presheaf.IsLocallySurjective (J.over X)
    (sliceMap (liftStrong.{max u v,max u v r} (HomwisePrestackification.unit J F))
      ((liftEquivalence.{max u v,max u v r} (F.obj (.mk (op X)))).functor.obj M)
      ((liftEquivalence.{max u v,max u v r} (F.obj (.mk (op X)))).functor.obj N) ≫ e.hom)
  have := lift_sliceMap_locallySurjective.{max u v,max u v r,r,w,u,v}
    F J (HomwisePrestackification.unit J F) M N
  infer_instance

def originalHomComparison : F.presheafHom M N ⋙ uliftFunctor.{max u v} ≅
    (enlargedInput F).presheafHom
      ((originalFiberEquivalence F X).functor.obj M)
      ((originalFiberEquivalence F X).functor.obj N) :=
  liftHomIso.{max u v,max u v r} F M N

/-- Actual composite arrow map, with the original Hom presheaf as source up to universe lift. -/
def originalHomMap := (originalHomComparison F M N).hom ≫ originalArrowMap J F M N

instance : Presheaf.IsLocallyInjective (J.over X) (originalHomMap J F M N) := by
  unfold originalHomMap
  infer_instance

instance : Presheaf.IsLocallySurjective (J.over X) (originalHomMap J F M N) := by
  unfold originalHomMap
  infer_instance

/-- The actual native unit component, composed with the comparison from the original fiber. -/
def originalUnitFunctor (X : C) :=
  (originalFiberEquivalence F X).functor ⋙ ((originalUnit J F).app (.mk (op X))).toFunctor

/-- The second stage on a corrected fiber, including its universe comparison. -/
def correctedFiberFunctor (X : C) :=
  (liftEquivalence.{max u v,max u v r} ((prestackify J F).obj (.mk (op X)))).functor ⋙
    OriginalSiteStackification.unitFunctor (enlargedPrestack J F) J (X := X)

def correctedFiberFullyFaithful (X : C) : (correctedFiberFunctor J F X).FullyFaithful :=
  ((liftEquivalence.{max u v,max u v r} ((prestackify J F).obj (.mk (op X)))).fullyFaithfulFunctor).comp
    (OriginalSiteStackification.unitFullyFaithful (enlargedPrestack J F) J)

theorem originalUnitFunctor_map (f : M ⟶ N) :
    (originalUnitFunctor J F X).map f = (correctedFiberFunctor J F X).map (unitHom J F f) := rfl
end OriginalUniverses
end SquareKit.OriginalSiteStackificationComposite
