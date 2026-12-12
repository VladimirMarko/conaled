import SquareKit.Internal.Cubical.SmoothPullbackPatch
import SquareKit.Internal.Cubical.SmoothPullbackComposition

/-! Lift the cap and walls over a given factorization of the base line.
Composition upstairs projects to a solution compatible with pasting. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Patching
universe u
variable {X : Siteᵒᵖ} {I : Cubeᵒᵖ}
variable {A B W V P Q : Ordinary.{u}} {α : A ⟶ B} {σ : W ⟶ V} {π : A ⟶ W} {τ : B ⟶ V}
    (e : IsPullback α π τ σ) {φ : Extent P} {L : Line P V} (b : Box τ L φ)
    (K : Line P W) (h : L = K.post σ)

def Box.liftAlong : Box π K φ where
  cap := e.lift b.cap (K.atEnd false) (by rw [b.start, h]; rfl)
  start := e.lift_snd _ _ _
  tube x hx r := pair e (b.tube x hx r) (K.val x r)
    ((b.over x hx r).trans (congrArg (fun t => Line.val t x r) h))
  over _ _ _ := pair_right _ _ _ _
  natural x hx r f k d := pair_move e _ _ _ _ _ _ (b.natural x hx r f k d) (K.natural x r f k)
  bottom {X I} x hx := by
    apply Types.ext_of_isPullback ((e.app X).app I)
    · exact (pair_left _ _ _ _).trans ((b.bottom x hx).trans
        (congrArg (fun a => atLabel a x) (e.lift_fst b.cap (K.atEnd false)
          (by rw [b.start,h]; rfl))).symm)
    · exact (pair_right _ _ _ _).trans
        (congrArg (fun a => atLabel a x) (e.lift_snd b.cap (K.atEnd false)
          (by rw [b.start,h]; rfl))).symm


theorem Box.liftAlong_cap :
    (b.liftAlong e K h).cap ≫ α = b.cap := e.lift_fst _ _ _

theorem Box.liftAlong_tube (x : Value P X I) (hx r) :
    atLabel α ((b.liftAlong e K h).tube x hx r) = b.tube x hx r :=
  pair_left e _ _ ((b.over x hx r).trans (congrArg (fun t => Line.val t x r) h))

namespace Composition
variable {F : Composition π} (hF : F.Lawful)

def project (F : Composition π) := F.comp K φ (b.liftAlong e K h) ≫ α

theorem project_over (hF : F.Lawful) : project e b K h F ≫ τ = L.atEnd true := by
  unfold project
  rw [Category.assoc,e.w,← Category.assoc,hF.over,h]
  rfl

theorem project_full (hF : F.Lawful) (x : Value P X I) (hx) :
    atLabel (project e b K h F) x = b.tube x hx (Cube.endpoint _ true) :=
  (congrArg (atLabel α) (hF.full _ _ (b.liftAlong e K h) x hx)).trans (b.liftAlong_tube e K h x hx _)

theorem project_reindex (hF : F.Lawful) (f : Q ⟶ P) :
    f ≫ project e b K h F = project e (b.reindex f) (K.reindex f)
      (congrArg (fun t => Line.reindex t f) h) F := by
  unfold project
  rw [← Category.assoc, hF.uniform]
  congr 2
  apply Box.ext
  · apply e.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (b.liftAlong_cap e K h)).trans
        ((b.reindex f).liftAlong_cap e _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (b.liftAlong e K h).start).trans
        ((Box.liftAlong e (b.reindex f) (K.reindex f) (congrArg (fun t => Line.reindex t f) h)).start).symm)
  · intros
    rfl

theorem project_pull {G : Composition τ} (hG : G.Lawful) :
    project e b K h (pull hG e) = G.comp _ _ b := by
  refine (pull_label hG e _).trans ?_
  exact comp_congr G _ h.symm rfl (b.liftAlong_cap e K h)
    (fun x hx _ r => b.liftAlong_tube e K h x hx r)

variable {E D : Ordinary.{u}} {β : E ⟶ A} {ρ : E ⟶ D} {δ : D ⟶ W}
theorem project_paste (hF : F.Lawful) (d : IsPullback β ρ π δ) (T : Line P D)
    (k : K = T.post δ) :
    project (d.paste_horiz e) b T (h.trans (congrArg (fun t => Line.post t σ) k))
      (pull hF d) = project e b K h F := by
  subst K
  unfold project
  rw [← Category.assoc, pull_label]
  congr 2
  apply Box.ext
  · apply e.hom_ext
    · change ((b.liftAlong (d.paste_horiz e) T h).cap ≫ β) ≫ α = _
      rw [Category.assoc]
      exact (b.liftAlong_cap (d.paste_horiz e) T h).trans (b.liftAlong_cap e (T.post δ) h).symm
    · change ((b.liftAlong (d.paste_horiz e) T h).cap ≫ β) ≫ π = _
      rw [Category.assoc,d.w,← Category.assoc,Box.start,Box.start]
      rfl
  · intro X I x hx r
    apply Types.ext_of_isPullback ((e.app X).app I)
    · exact (b.liftAlong_tube (d.paste_horiz e) T h x hx r).trans
        (b.liftAlong_tube e (T.post δ) h x hx r).symm
    · exact (Patching.square d.w _).trans ((congrArg (atLabel δ)
        ((b.liftAlong (d.paste_horiz e) T h).over x hx r)).trans
          ((b.liftAlong e (T.post δ) h).over x hx r).symm)

theorem project_congr {α' : A ⟶ B} {σ' : W ⟶ V}
    (e' : IsPullback α' π τ σ') (h' : L = K.post σ') {G : Composition π}
    (a : α = α') (c : σ = σ') (r : F = G) :
    project e b K h F = project e' b K h' G := by
  subst α' σ' G
  rfl

theorem project_post (F : Composition π) (c : Box π K φ) :
    project e (c.post e.w) K rfl F = F.comp _ _ c ≫ α := by
  unfold project
  congr 2
  apply Box.ext
  · apply e.hom_ext
    · exact (c.post e.w).liftAlong_cap e K rfl
    · exact ((Box.liftAlong e (c.post e.w) K rfl).start).trans c.start.symm
  · intro X I x hx r
    apply Types.ext_of_isPullback ((e.app X).app I)
    · exact (c.post e.w).liftAlong_tube e K rfl x hx r
    · exact ((Box.liftAlong e (c.post e.w) K rfl).over x hx r).trans (c.over x hx r).symm
end Composition
end SquareKit.Cubical.SmoothModes
