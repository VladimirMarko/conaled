import SquareKit.Internal.Cubical.SmoothExtentPart
import SquareKit.Internal.Cubical.SmoothSectionApplication
import SquareKit.Internal.Cubical.SmoothSumComposition

/-! Glue a partial display to an ambient one by a dependent product over
the face of the ambient space. This construction requires no filling on
the face inclusion. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite Limits SmoothPresentationSite IndexedTree SectionSpace
universe u v
variable {W T A P Q : Ordinary.{u}} {θ : Extent W} {a : A ⟶ W}
    {t : T ⟶ θ.part} {e : T ⟶ A}

structure Glue (θ : Extent W) (a : A ⟶ W) (t : T ⟶ θ.part) (e : T ⟶ A) : Prop where
  over : e ≫ a = t ≫ θ.incl

namespace Glue
variable (g : Glue θ a t e)
theorem full (g : Glue θ a t e) : ((θ.reindex a).reindex e).Full := by
  intro X I x
  have h := congrArg (fun m => atLabel m x) g.over
  change Face.Full (θ.val (atLabel (e ≫ a) x))
  rw [h]
  exact (atLabel t x).property

abbrev faceMap (g : Glue θ a t e) := (θ.reindex a).into e g.full
abbrev glued (g : Glue θ a t e) := (space (θ.reindex a).incl (𝟙 _) g.faceMap).left
abbrev unglue (g : Glue θ a t e) : g.glued ⟶ A := display (θ.reindex a).incl (𝟙 _) g.faceMap
abbrev proj (g : Glue θ a t e) := g.unglue ≫ a

theorem small (ha : SmallFibers.{u, v} a) (ht : SmallFibers.{u, v} t) :
    SmallFibers.{u, v} g.proj := by
  refine SmallFibers.comp (SectionSpace.small_fibers _ ?_ ?_) ha
  · intro X I x
    have : Subsingleton {z : Value (θ.reindex a).part X I // atLabel (θ.reindex a).incl z = x} :=
      ⟨fun z w => Subtype.ext (Subtype.ext (z.property.trans w.property.symm))⟩
    exact small_of_injective (f := fun _ => ()) (fun _ _ _ => Subsingleton.elim _ _)
  · intro X I z
    let y := atLabel (θ.along a) z
    have : Small.{v} {x : Value T X I // atLabel t x = y} := ht y
    have l : g.faceMap ≫ θ.along a = t := by
      apply (cancel_mono θ.incl).1
      exact g.over
    refine small_of_injective (f := fun x => (⟨x.val, ?_⟩ : {x : Value T X I // atLabel t x = y}))
      (fun _ _ k => Subtype.ext (congrArg (fun m : {x : Value T X I // atLabel t x = y} => m.val) k))
    refine (congrArg (fun m => atLabel m x.val) l.symm).trans ?_
    exact congrArg (atLabel (θ.along a)) x.property

abbrev restriction (b : P ⟶ A) :=
  IsPullback.isoIsPullback _ _ ((θ.reindex a).along_square b).flip
    (IsPullback.of_hasPullback b (θ.reindex a).incl)

theorem restriction_fst (b : P ⟶ A) :
    (restriction (θ := θ) (a := a) b).hom ≫ pullback.fst _ _ =
      ((θ.reindex a).reindex b).incl :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

theorem restriction_snd (b : P ⟶ A) :
    (restriction (θ := θ) (a := a) b).hom ≫ pullback.snd _ _ = (θ.reindex a).along b :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

def partialEquiv (g : Glue θ a t e) (b : P ⟶ A) :
    (Over.mk b ⟶ space (θ.reindex a).incl (𝟙 _) g.faceMap) ≃
      {y : ((θ.reindex a).reindex b).part ⟶ T //
        y ≫ e = ((θ.reindex a).reindex b).incl ≫ b} :=
  (read _ _ _ _).trans {
    toFun z := ⟨(restriction b).hom ≫ z.val, by
      have l : z.val ≫ g.faceMap = pullback.snd b (θ.reindex a).incl :=
        z.property.trans (Category.comp_id _)
      change _ ≫ g.faceMap ≫ (θ.reindex a).incl = _
      rw [← Category.assoc, Category.assoc _ z.val, l, restriction_snd]
      exact ((θ.reindex a).along_square b).w⟩
    invFun y := ⟨(restriction b).inv ≫ y.val, by
      apply (cancel_epi (restriction (θ := θ) (a := a) b).hom).1
      apply (cancel_mono (θ.reindex a).incl).1
      simp only [Iso.hom_inv_id_assoc, Category.id_comp, Category.assoc]
      exact y.property.trans ((θ.reindex a).along_square b).w.symm |>.trans
        (congrArg (· ≫ (θ.reindex a).incl) (restriction_snd b).symm |>.trans (Category.assoc _ _ _))⟩
    left_inv z := Subtype.ext (Iso.inv_hom_id_assoc _ _)
    right_inv y := Subtype.ext (Iso.hom_inv_id_assoc _ _)
  }

def get (g : Glue θ a t e) (s : P ⟶ g.glued) :
    (θ.reindex (s ≫ g.proj)).part ⟶ T :=
  (g.partialEquiv (s ≫ g.unglue) (Over.homMk s rfl)).val

theorem get_over (s : P ⟶ g.glued) :
    g.get s ≫ e = (θ.reindex (s ≫ g.proj)).incl ≫ s ≫ g.unglue :=
  (g.partialEquiv (s ≫ g.unglue) (Over.homMk s rfl)).property

def introMap (g : Glue θ a t e) (b : P ⟶ A) (y : (θ.reindex (b ≫ a)).part ⟶ T)
    (w : y ≫ e = (θ.reindex (b ≫ a)).incl ≫ b) : P ⟶ g.glued :=
  ((g.partialEquiv b).symm ⟨y, w⟩).left

theorem intro_unglue (b : P ⟶ A) (y : (θ.reindex (b ≫ a)).part ⟶ T)
    (w : y ≫ e = (θ.reindex (b ≫ a)).incl ≫ b) : g.introMap b y w ≫ g.unglue = b :=
  Over.w ((g.partialEquiv b).symm ⟨y, w⟩)

theorem get_pre (s : P ⟶ g.glued) (σ : Q ⟶ P) :
    g.get (σ ≫ s) = (θ.reindex (s ≫ g.proj)).along σ ≫ g.get s := by
  let f : Over.mk (s ≫ g.unglue) ⟶ space (θ.reindex a).incl (𝟙 _) g.faceMap := Over.homMk s rfl
  let k : Over.mk ((σ ≫ s) ≫ g.unglue) ⟶ Over.mk (s ≫ g.unglue) :=
    Over.homMk σ (Category.assoc _ _ _).symm
  let m := ((Over.pullback (θ.reindex a).incl).map k).left
  have h : (restriction (θ := θ) (a := a) ((σ ≫ s) ≫ g.unglue)).hom ≫ m =
      (θ.reindex (s ≫ g.proj)).along σ ≫ (restriction (θ := θ) (a := a) (s ≫ g.unglue)).hom := by
    apply (cancel_mono (pullback.fst (s ≫ g.unglue) (θ.reindex a).incl)).1
    have l : m ≫ pullback.fst (s ≫ g.unglue) (θ.reindex a).incl =
        pullback.fst ((σ ≫ s) ≫ g.unglue) (θ.reindex a).incl ≫ σ := pullback.lift_fst _ _ _
    erw [Category.assoc _ m, l, ← Category.assoc (restriction _).hom, restriction_fst,
      Category.assoc _ (restriction _).hom, restriction_fst]
    rfl
  exact (congrArg ((restriction (θ := θ) (a := a) ((σ ≫ s) ≫ g.unglue)).hom ≫ ·)
    (read_pre f k)).trans ((Category.assoc _ m _).symm.trans
      ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

end Glue
end SquareKit.Cubical.SmoothModes
