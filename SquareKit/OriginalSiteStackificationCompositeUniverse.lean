import SquareKit.OriginalSiteStackificationCompositeLift
import SquareKit.HomwisePrestackification.HomComparison

/-! Original Hom presheaves under coherent fiber enlargement. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.OriginalSiteStackificationComposite
open CategoryTheory Opposite Bicategory
attribute [local instance] uliftCategory
universe a b r w u v
variable {C : Type u} [Category.{v} C]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}) {X : C}

def liftHomIso (M N : F.obj (.mk (op X))) :
    F.presheafHom M N ⋙ uliftFunctor.{a} ≅
      (liftInput.{a,b} F).presheafHom
        ((liftEquivalence.{a,b} (F.obj (.mk (op X)))).functor.obj M)
        ((liftEquivalence.{a,b} (F.obj (.mk (op X)))).functor.obj N) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B p
    ext h
    change ULift.{a} ((F.map A.unop.hom.op.toLoc).toFunctor.obj M ⟶
      (F.map A.unop.hom.op.toLoc).toFunctor.obj N) at h
    simp [Pseudofunctor.presheafHom, Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
      liftInput, liftCat, liftFunctor, liftNatTrans, liftCompIso, liftEquivalence,
      ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
      ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor,
      Pseudofunctor.mapComp', Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp]
    apply ULift.ext
    dsimp only [Prefunctor.comp_map, Functor.comp_map,
      ULiftHom.category, uliftCategory, liftCategory]
    erw [Category.id_comp]
    rfl)

instance lift_isPrestack (J : GrothendieckTopology C) [F.IsPrestack J] :
    (liftInput.{a,b} F).IsPrestack J where
  isSheaf {X} M N := by
    let m := (liftEquivalence.{a,b} (F.obj (.mk (op X)))).inverse.obj M
    let n := (liftEquivalence.{a,b} (F.obj (.mk (op X)))).inverse.obj N
    apply (Presheaf.isSheaf_of_iso_iff (liftHomIso.{a,b} F m n)).mp
    rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_comp_uliftFunctor_iff,
      ← isSheaf_iff_isSheaf_of_type]
    exact Pseudofunctor.IsPrestack.isSheaf J m n

instance lift_isGroupoid [∀ X : C, IsGroupoid (F.obj (.mk (op X)))] (X : C) :
    IsGroupoid ((liftInput.{a,b} F).obj (.mk (op X))) := by
  exact CategoryTheory.isGroupoid_of_reflects_iso
    (liftEquivalence.{a,b} (F.obj (.mk (op X)))).inverse

section Local
variable {D : Type u} [Category.{v} D] (J : GrothendieckTopology D)
variable {P Q : Dᵒᵖ ⥤ Type r} (f : P ⟶ Q)

instance ulift_locallyInjective [Presheaf.IsLocallyInjective J f] :
    Presheaf.IsLocallyInjective J (Functor.whiskerRight f uliftFunctor.{a}) where
  equalizerSieve_mem {U} x y h := by
    change ULift.{a} (P.obj U) at x y
    change ULift.up (f.app U x.down) = ULift.up (f.app U y.down) at h
    apply J.superset_covering (S := Presheaf.equalizerSieve (F := P) x.down y.down) _
      (Presheaf.equalizerSieve_mem J f x.down y.down (congrArg ULift.down h))
    intro V g hg
    exact congrArg ULift.up hg

instance ulift_locallySurjective [Presheaf.IsLocallySurjective J f] :
    Presheaf.IsLocallySurjective J (Functor.whiskerRight f uliftFunctor.{a}) where
  imageSieve_mem {U} x := by
    change ULift.{a} (Q.obj (op U)) at x
    apply J.superset_covering (S := Presheaf.imageSieve f x.down) _
      (Presheaf.imageSieve_mem J f x.down)
    rintro V g ⟨y, hy⟩
    exact ⟨ULift.up y, congrArg ULift.up hy⟩
end Local

open scoped Pseudofunctor.StrongTrans
open HomwisePrestackification StackDescentTransformation
variable {G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r,w}}

theorem lift_sliceMap (α : F ⟶ G) (M N : F.obj (.mk (op X))) :
    (liftHomIso.{a,b} F M N).hom ≫
      sliceMap (liftStrong.{a,b} α)
        ((liftEquivalence.{a,b} (F.obj (.mk (op X)))).functor.obj M)
        ((liftEquivalence.{a,b} (F.obj (.mk (op X)))).functor.obj N) =
    Functor.whiskerRight (sliceMap α M N) uliftFunctor.{a} ≫
      (liftHomIso.{a,b} G ((component α X).obj M) ((component α X).obj N)).hom := by
  ext A h
  change ULift.{a} ((F.map A.unop.hom.op.toLoc).toFunctor.obj M ⟶
    (F.map A.unop.hom.op.toLoc).toFunctor.obj N) at h
  simp [liftHomIso, sliceMap, mapHom, component, comparison, liftStrong,
    liftInput, liftCat, liftFunctor, liftNatTrans, liftCompIso, liftEquivalence,
    ULiftHomULiftCategory.equiv, ULiftHom.equiv, ULift.equivalence,
    ULiftHom.up, ULiftHom.down, ULift.upFunctor, ULift.downFunctor]
  apply ULift.ext
  dsimp only [Prefunctor.comp_map, Functor.comp_map, ULiftHom.category, uliftCategory, liftCategory]
  erw [Category.id_comp, Category.id_comp]
  rfl

instance lift_sliceMap_locallyInjective (J : GrothendieckTopology C) (α : F ⟶ G)
    (M N : F.obj (.mk (op X))) [Presheaf.IsLocallyInjective (J.over X) (sliceMap α M N)] :
    Presheaf.IsLocallyInjective (J.over X)
      (sliceMap (liftStrong.{a,b} α)
        ((liftEquivalence.{a,b} (F.obj (.mk (op X)))).functor.obj M)
        ((liftEquivalence.{a,b} (F.obj (.mk (op X)))).functor.obj N)) := by
  let e := liftHomIso.{a,b} F M N
  have : Presheaf.IsLocallyInjective (J.over X)
      (e.hom ≫ sliceMap (liftStrong.{a,b} α) _ _) := by
    rw [lift_sliceMap]
    infer_instance
  exact Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective
    (J.over X) e.hom _

instance lift_sliceMap_locallySurjective (J : GrothendieckTopology C) (α : F ⟶ G)
    (M N : F.obj (.mk (op X))) [Presheaf.IsLocallySurjective (J.over X) (sliceMap α M N)] :
    Presheaf.IsLocallySurjective (J.over X)
      (sliceMap (liftStrong.{a,b} α)
        ((liftEquivalence.{a,b} (F.obj (.mk (op X)))).functor.obj M)
        ((liftEquivalence.{a,b} (F.obj (.mk (op X)))).functor.obj N)) := by
  let e := liftHomIso.{a,b} F M N
  have : Presheaf.IsLocallySurjective (J.over X)
      (e.hom ≫ sliceMap (liftStrong.{a,b} α) _ _) := by
    rw [lift_sliceMap]
    infer_instance
  exact Presheaf.isLocallySurjective_of_isLocallySurjective (J.over X) e.hom _
end SquareKit.OriginalSiteStackificationComposite
