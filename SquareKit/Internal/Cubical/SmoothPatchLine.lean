import SquareKit.Internal.Cubical.SmoothSectionLine
import SquareKit.Internal.Cubical.SmoothLocalComposition

/-! A line of patches varies both the operation and its inverse. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {M W : Ordinary.{u}} {p : M ⟶ W}

structure PatchLine (p : M ⟶ W) where
  action : Line (PatchInput.all p) M
  over : action.Above p (.const (PatchInput.projection p))
  witness : Line (cylinder (Covered.all M)) M
  above : witness.Above p (.const (parameter _ ≫ Covered.projection p))
  start : witness.atEnd false = cylinderMap (Covered.unitMap p) ≫ action.traceMap
  finish : witness.atEnd true = parameter _ ≫ Covered.forget M

namespace PatchLine
variable (K : PatchLine p)
abbrev forget (M : Ordinary.{u}) := parameter (Extent.top M)
abbrev change (p : M ⟶ W) : IsPullback (forget M) (cylinderMap p) p (forget W) :=
  (cylinder_square p).flip

def patch : Patching (Projection.ofMap (cylinderMap p)) where
  patch hs w d hd :=
    ⟨K.action.val (PatchInput.change (change p) ⟨_, hs, w, d, hd⟩) w.r, rfl, w.r⟩
  patch_over hs w d hd := Side.ext (K.over _ _) rfl
  patch_move hs w d hd f k := by
    let x : PatchInput (cylinderMap p) _ _ := ⟨_, hs, w, d, hd⟩
    refine (Side.move_eq _ f k).trans ?_
    refine Side.ext ((K.action.natural (PatchInput.change (change p) x) w.r f k).trans ?_)
      (congrArg Side.r (Side.move_eq w f k)).symm
    refine congrArg₂ (fun y i => K.action.val y i) ?_ (congrArg Side.r (Side.move_eq w f k)).symm
    exact (label_move (PatchInput.changeMap (change p)) x f k).symm.trans
      (congrArg (atLabel (PatchInput.changeMap (change p))) (PatchInput.move_eq x f k))
  inverse S hs x j := ⟨K.witness.val ⟨⟨S, hs, x.x⟩, rfl, x.r⟩ j, rfl, x.r⟩
  inverse_over S hs x j := Side.ext (K.above _ _) rfl
  zero S hs x := by
    refine Side.ext ?_ rfl
    let a : Covered (cylinder M) _ _ := ⟨S, hs, x⟩
    refine (congrArg (fun t : cylinder (Covered.all M) ⟶ M =>
      atLabel t ⟨⟨S, hs, x.x⟩, rfl, x.r⟩) K.start).trans ?_
    exact congrArg (fun y => K.action.val y x.r)
      (congrArg (fun t => atLabel t a) (Covered.unit_change (change p)).symm)
  one S hs x := Side.ext (congrArg (fun t : cylinder (Covered.all M) ⟶ M =>
    atLabel t ⟨⟨S, hs, x.x⟩, rfl, x.r⟩) K.finish) rfl
  inverse_move S hs x j f k := by
    refine (Side.move_eq _ f k).trans ?_
    rw [Side.move_eq (φ := Extent.top M) x f k]
    refine Side.ext ((K.witness.natural ⟨⟨S, hs, x.x⟩, rfl, x.r⟩ j f k).trans ?_) rfl
    exact congrArg (fun y => K.witness.val y _)
      ((Side.move_eq _ f k).trans (Side.ext (Covered.move_eq _ _ _) rfl))

theorem endpoint_square (p : M ⟶ W) (i : Bool) :
    IsPullback (Vertical.insert M i) p (cylinderMap p) (Vertical.insert W i) := by
  have e : IsPullback (Vertical.insert M i ≫ forget M) p p (Vertical.insert W i ≫ forget W) :=
    show IsPullback (𝟙 M) p p (𝟙 W) from IsPullback.of_horiz_isIso ⟨by simp⟩
  exact e.of_right rfl (change p)

abbrev atEnd (K : PatchLine p) (i : Bool) := K.patch.pull (endpoint_square p i)

theorem atEnd_action (i : Bool) (x : PatchInput p X I) :
    atLabel (PatchInput.apply (K.atEnd i)) x = K.action.val x (Cube.endpoint _ i) :=
  congrArg (atLabel (forget M)) (K.patch.pull_patch (endpoint_square p i) x.covers x.base x.data x.over)

theorem atEnd_inverse (i : Bool) (x : Covered M X I) (j : Chain.Weight I) :
    (K.atEnd i).inverse _ x.covers x.val j = K.witness.val ⟨x, rfl, Cube.endpoint _ i⟩ j :=
  congrArg (atLabel (forget M)) (K.patch.pull_inverse (endpoint_square p i) _ x.covers x.val j)

theorem atEnd_ext {K L : PatchLine p} {i j : Bool}
    (a : ∀ {X I} (x : PatchInput p X I), K.action.val x (Cube.endpoint _ i) =
      L.action.val x (Cube.endpoint _ j))
    (b : ∀ {X I} (x : Covered M X I) (s : Chain.Weight I),
      K.witness.val ⟨x, rfl, Cube.endpoint _ i⟩ s = L.witness.val ⟨x, rfl, Cube.endpoint _ j⟩ s) :
    K.atEnd i = L.atEnd j := by
  apply Patching.ext
  · intro X I S hs w d hd
    let x : PatchInput p X I := ⟨S, hs, w, d, hd⟩
    exact (K.atEnd_action i x).trans ((a x).trans (L.atEnd_action j x).symm)
  · intro X I S hs m r
    let x : Covered M X I := ⟨S, hs, m⟩
    exact (K.atEnd_inverse i x r).trans ((b x r).trans (L.atEnd_inverse j x r).symm)

end PatchLine
end SquareKit.Cubical.SmoothModes
