import SquareKit.Internal.Cubical.SmoothPatchProjection
import SquareKit.Internal.Cubical.SmoothReadSquare
import SquareKit.Internal.Cubical.SmoothVerticalAlong
import SquareKit.Internal.Cubical.SmoothSectionComposition

/-! The space of patch maps, together with an inverse path over each
covered element. Its composition does not require a chosen patch. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.PatchSpace
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree SectionSpace
universe u
variable {M W A P B Q : Ordinary.{u}} (p : M ⟶ W)
abbrev maps := space (PatchInput.projection p) (PatchInput.projection p) p
abbrev args := pullback (maps p).hom (Covered.projection p)
abbrev first : args p ⟶ (maps p).left := pullback.fst _ _
abbrev second : args p ⟶ Covered.all M := pullback.snd _ _
abbrev base := first p ≫ (maps p).hom
def input : args p ⟶ pullback (maps p).hom (PatchInput.projection p) :=
  pullback.lift (first p) (second p ≫ Covered.unitMap p) (pullback.condition (f := (maps p).hom)
    (g := Covered.projection p))

abbrev atUnit := input p ≫ evaluation (PatchInput.projection p) (PatchInput.projection p) p
abbrev ends (i : Bool) := if i then second p ≫ Covered.forget M else atUnit p

theorem along : Vertical.Along p (base p) (ends p) where
  over i := by
    cases i
    · change (_ ≫ evaluation _ _ _) ≫ p = _
      rw [Category.assoc, evaluation_over, ← pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ (maps p).hom) (pullback.lift_fst _ _ _)
    · exact (Category.assoc _ _ _).trans (pullback.condition (f := (maps p).hom)
        (g := Covered.projection p)).symm

abbrev witnesses := space (first p) (𝟙 _) (along p).display
abbrev total := (witnesses p).left
abbrev projection := (witnesses p).hom ≫ (maps p).hom

variable {p} {F : Composition p} (hF : F.Lawful)

def composition (hF : F.Lawful) : Composition (projection p) :=
  Composition.total (SectionSpace.compose (𝟙 _)
    (Composition.pull_lawful (Covered.projection_lawful hF)
      (IsPullback.of_hasPullback (maps p).hom (Covered.projection p)).flip)
    ((along p).lawful hF))
    (SectionSpace.compose_lawful _ (PatchInput.projection_lawful hF) hF)

theorem lawful (hF : F.Lawful) : (composition hF).Lawful :=
  Composition.total_lawful (SectionSpace.compose_lawful (𝟙 _)
    (Composition.pull_lawful (Covered.projection_lawful hF)
      (IsPullback.of_hasPullback (maps p).hom (Covered.projection p)).flip)
    ((along p).lawful hF))
    (SectionSpace.compose_lawful _ (PatchInput.projection_lawful hF) hF)

variable {α : A ⟶ M} {π : A ⟶ P} {σ : P ⟶ W} (e : IsPullback α π p σ)
    {m : P ⟶ (maps p).left} (h : m ≫ (maps p).hom = σ)

def applyAt (e : IsPullback α π p σ) (h : m ≫ (maps p).hom = σ) :=
  atSquare (i := PatchInput.projection p) (q := p) (PatchInput.change_square e).flip m h

def argAt (e : IsPullback α π p σ) (h : m ≫ (maps p).hom = σ) : Covered.all A ⟶ args p :=
  pullback.lift (Covered.projection π ≫ m) (Covered.postMap α)
    ((Category.assoc _ _ _).trans ((congrArg (Covered.projection π ≫ ·) h).trans
      (Covered.change_square e).w.symm))

theorem argAt_congr {n : P ⟶ (maps p).left} (k : n ≫ (maps p).hom = σ)
    (a : m = n) : argAt e h = argAt e k := by
  subst n
  rfl

theorem arg_square : IsPullback (Covered.projection π) (argAt e h) m (first p) := by
  have r := (Covered.change_square e).flip
  rw [← h] at r
  have k : argAt e h ≫ second p = Covered.postMap α := pullback.lift_snd _ _ _
  rw [← k] at r
  exact r.of_bot (pullback.lift_fst _ _ _).symm
    (IsPullback.of_hasPullback (maps p).hom (Covered.projection p))

theorem arg_unit : argAt e h ≫ atUnit p = Covered.unitMap π ≫ applyAt e h := by
  let f := PatchInput.projection p
  let q := (PatchInput.change_square e).flip
  let k := q.isoPullback
  let g : Over.mk σ ⟶ maps p := Over.homMk m h
  have l : argAt e h ≫ input p = (Covered.unitMap π ≫ k.hom) ≫ ((Over.pullback f).map g).left := by
    apply pullback.hom_ext <;> simp [k, g, Over.pullback, Covered.unit_change, f]
    · erw [show input p ≫ pullback.fst _ _ = first p from pullback.lift_fst _ _ _]
      exact pullback.lift_fst _ _ _
    · erw [show input p ≫ pullback.snd _ _ = second p ≫ Covered.unitMap p from pullback.lift_snd _ _ _,
        ← Category.assoc, show argAt e h ≫ second p = Covered.postMap α from pullback.lift_snd _ _ _]
  have j := read_pre (𝟙 (maps p)) g
  rw [Category.comp_id] at j
  unfold atUnit
  rw [← Category.assoc, l, Category.assoc]
  exact ((congrArg ((Covered.unitMap π ≫ k.hom) ≫ ·) j.symm).trans (Category.assoc _ _ _))

theorem arg_base : argAt e h ≫ base p = Covered.projection π ≫ σ := by
  unfold base
  rw [← Category.assoc, show argAt e h ≫ first p = Covered.projection π ≫ m from
    pullback.lift_fst _ _ _, Category.assoc, h]

theorem arg_last : argAt e h ≫ ends p true = Covered.forget A ≫ α :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ Covered.forget M) (show argAt e h ≫ second p = Covered.postMap α from
      pullback.lift_snd _ _ _))

end SquareKit.Cubical.SmoothModes.PatchSpace
