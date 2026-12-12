import Mathlib.CategoryTheory.ShrinkYoneda
import SquareKit.Internal.Cubical.SmoothMixedCharts

/-! Choose small representatives once over the whole base. Recover
the original display as a pullback over the code map. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection
universe u
open Charts IndexedTree
variable {Ξ : Large.{u}}
variable {V W : Ordinary.{u+1}} (π : V ⟶ W) (h : SmallFibers.{u+1,u} π)

theorem small_fiber (h : SmallFibers.{u+1,u} π) : FunctorToTypes.Small.{u} (fiber π) :=
  fun x => @h (op x.obj.unop.1) (op x.obj.unop.2) x.val

def shrink (h : SmallFibers.{u+1,u} π) : FamilyOn (flat.obj W) :=
  letI := small_fiber π h
  FunctorToTypes.shrink.{u} (fiber π)

def shrinkIso (h : SmallFibers.{u+1,u} π) : shrink π h ⋙ uliftFunctor.{u+1,u} ≅ fiber π := by
  letI := small_fiber π h
  refine NatIso.ofComponents (fun x => (Equiv.ulift.trans (equivShrink.{u} ((fiber π).obj x)).symm).toIso) ?_
  intro x y f
  apply ConcreteCategory.hom_ext
  intro z
  exact (equivShrink.{u} _).symm_apply_apply _

variable {A B : Ty Ξ} (e : A ≅ B)
def spaceIso : extension A ≅ extension B :=
  (Over.forget Ξ).mapIso ((ElementFamilies.totalFunctor Ξ).mapIso e)

theorem space_square : IsPullback (spaceIso e).hom (p A) (p B) (𝟙 _) := by
  apply IsPullback.of_horiz_isIso
  constructor
  rw [Category.comp_id]
  exact ((ElementFamilies.totalFunctor Ξ).mapIso e).hom.w

def shrinkTotal (h : SmallFibers.{u+1,u} π) :=
  presentation.functor.mapIso (spaceIso (shrinkIso π h)) ≪≫ totalIso π

theorem shrink_square (h : SmallFibers.{u+1,u} π) :
    IsPullback (shrinkTotal π h).hom (bigDisplay (shrink π h)) π
      (presentation.counitIso.app W).hom := by
  have e := ((space_square (shrinkIso π h)).map presentation.functor).paste_horiz (total_square π)
  rw [presentation.functor.map_id, Category.id_comp] at e
  exact e

theorem unshrink_square (h : SmallFibers.{u+1,u} π) :
    IsPullback (shrinkTotal π h).inv π (bigDisplay (shrink π h))
      (presentation.counitIso.app W).inv := by
  apply IsPullback.of_horiz_isIso
  constructor
  rw [Iso.inv_comp_eq, ← Category.assoc, (shrink_square π h).w, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

variable (h : SmallFibers.{u+1,u} π) {F : Composition π} (hF : F.Lawful)

def present (h : SmallFibers.{u+1,u} π) {F : Composition π} (hF : F.Lawful) :
    FilledOn (flat.obj W) where
  family := shrink π h
  comp := Composition.pull hF (shrink_square π h)
  lawful := Composition.pull_lawful hF (shrink_square π h)

def presentLocal (R : Patching (Projection.ofMap π)) (h : SmallFibers.{u+1,u} π)
    {F : Composition π} (hF : F.Lawful) : LocalOn (flat.obj W) :=
  ⟨present π h hF, R.pull (shrink_square π h)⟩

section
variable (U : FamilyOn Ξ)
variable {S : System.{u} (Site × Cube)}
    (e : S.dataFunctor ⟶ PresheafFamily.system.dataFunctor)
    (c : Ξ ⟶ S.codes) (E : c.mapElements ⋙ decoder e ≅ U)

abbrev classifyOn (E : c.mapElements ⋙ decoder e ≅ U) :=
  (spaceIso (Functor.isoWhiskerRight E.symm uliftFunctor.{u+1,u})).hom ≫ lift (decoding e) c

theorem on_square (E : c.mapElements ⋙ decoder e ≅ U) :
    IsPullback (presentation.functor.map (classifyOn U e c E)) (bigDisplay U)
      (universal e) (presentation.functor.map c) := by
  have q := (space_square (Functor.isoWhiskerRight E.symm uliftFunctor.{u+1,u})).paste_horiz
    (extension_pullback (decoding e) c)
  rw [Category.id_comp] at q
  exact q.map _

end

variable {S : System.{u} (Site × Cube)} (p₀ : S.dataFunctor ⟶ PresheafFamily.system.dataFunctor)
    (c : flat.obj W ⟶ S.codes) (E : c.mapElements ⋙ decoder p₀ ≅ shrink π h)

def decodedTotal (E : c.mapElements ⋙ decoder p₀ ≅ shrink π h) :=
  spaceIso (Functor.isoWhiskerRight E.symm uliftFunctor.{u+1,u})

def classifyLarge (E : c.mapElements ⋙ decoder p₀ ≅ shrink π h) :=
  (shrinkTotal π h).inv ≫ presentation.functor.map
    (classifyOn (shrink π h) p₀ c E)

theorem large_pullback :
    IsPullback (classifyLarge π h p₀ c E) π (universal p₀)
      ((presentation.counitIso.app W).inv ≫ presentation.functor.map c) :=
  (unshrink_square π h).paste_horiz (on_square (shrink π h) p₀ c E)

theorem filled_large (hF : F.Lawful) :
    let D := present π h hF
    IsPullback (classifyLarge π h underlying D.code D.recovery) π (universal underlying)
      ((presentation.counitIso.app W).inv ≫ presentation.functor.map D.code) :=
  large_pullback π h underlying _ (present π h hF).recovery

theorem local_large (R : Patching (Projection.ofMap π)) (hF : F.Lawful) :
    let D := presentLocal π R h hF
    let forget := forgetPatch ≫ underlying
    IsPullback (classifyLarge π h forget D.code D.recovery) π (universal forget)
      ((presentation.counitIso.app W).inv ≫ presentation.functor.map D.code) :=
  large_pullback π h (forgetPatch ≫ underlying) _ (presentLocal π R h hF).recovery
end SquareKit.Cubical.SmoothModes.Mixed
