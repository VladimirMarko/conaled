import SquareKit.Internal.Cubical.SmoothEquivFiber

/-! Move relative extension from the face to the ambient family.
No composition on the face inclusion is needed. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.FiberExtension
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart
universe u
variable {P Q A B T W : Ordinary.{u}} {φ : Extent P} {θ : Extent W}
    {a : A ⟶ W} {b : B ⟶ θ.part} {α : B ⟶ A} {e : T ⟶ B}
    (q : IsPullback α b a θ.incl)
    (d : PartialFiber a (e ≫ α) φ) (h : (θ.reindex (d.b ≫ a)).Full)

abbrev base (h : (θ.reindex (d.b ≫ a)).Full) := θ.into (d.b ≫ a) h
abbrev target (h : (θ.reindex (d.b ≫ a)).Full) :=
  q.lift d.b (base d h) rfl

include q in
theorem path_exists (h : (θ.reindex (d.b ≫ a)).Full) :
    ∃ L : Line φ.part B, L.post α = d.path ∧ L.post b = Line.const (φ.incl ≫ base d h) :=
  Line.pullback q _ _ (Line.ext d.above)

def restrict (h : (θ.reindex (d.b ≫ a)).Full) :
    PartialFiber b e φ where
  b := target q d h
  y := d.y
  path := (path_exists q d h).choose
  above := by
    rw [show target q d h ≫ b = base d h from q.lift_snd _ _ _]
    exact fun x r => congrArg (fun L : Line φ.part θ.part => L.val x r) (path_exists q d h).choose_spec.2
  start := by
    apply q.hom_ext
    · rw [Category.assoc, ← d.start]
      exact congrArg (fun L => Line.atEnd L false) (path_exists q d h).choose_spec.1
    · refine (congrArg (fun L => Line.atEnd L false) (path_exists q d h).choose_spec.2).trans ?_
      apply (cancel_mono θ.incl).1
      rw [Category.assoc _ b, ← q.w, Category.assoc d.y, ← Category.assoc e]
      exact d.over.symm
  finish := by
    apply q.hom_ext
    · rw [Category.assoc, show target q d h ≫ α = d.b from q.lift_fst _ _ _]
      exact (congrArg (fun L => Line.atEnd L true) (path_exists q d h).choose_spec.1).trans d.finish
    · rw [Category.assoc, show target q d h ≫ b = base d h from q.lift_snd _ _ _]
      exact congrArg (fun L => Line.atEnd L true) (path_exists q d h).choose_spec.2

theorem restrict_pre (σ : Q ⟶ P) :
    (restrict q d h).pre σ = restrict q (d.pre σ) (fun x => h (atLabel σ x)) := by
  let k : (θ.reindex ((d.pre σ).b ≫ a)).Full := fun x => h (atLabel σ x)
  have r : σ ≫ target q d h = target q (d.pre σ) k := by
    apply q.hom_ext
    · unfold target
      exact (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (q.lift_fst _ _ _)).trans (q.lift_fst _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (q.lift_snd _ _ _)).trans (q.lift_snd _ _ _).symm)
  have u : (restrict q d h).path.reindex (φ.along σ) = (restrict q (d.pre σ) k).path := by
    have l : ((restrict q d h).path.reindex (φ.along σ)).traceMap =
        (restrict q (d.pre σ) k).path.traceMap := by
      apply q.hom_ext
      · exact congrArg Line.traceMap ((congrArg (fun L => Line.reindex L (φ.along σ))
          (path_exists q d h).choose_spec.1).trans (path_exists q (d.pre σ) k).choose_spec.1.symm)
      · exact congrArg Line.traceMap ((congrArg (fun L => Line.reindex L (φ.along σ))
          (path_exists q d h).choose_spec.2).trans (path_exists q (d.pre σ) k).choose_spec.2.symm)
    exact congrArg Line.fromTrace l
  unfold PartialFiber.pre restrict
  congr 1

variable (E : FiberExtension b e (Extent.top θ.part))
def ambient : FiberExtension a (e ≫ α) θ where
  lift d h := E.lift (restrict q d h) (fun _ => rfl)
  path d h := (E.path (restrict q d h) (fun _ => rfl)).post α

theorem ambient_lawful (hE : E.Lawful) : (ambient q E).Lawful where
  above {P φ} d h {X I} x r := by
    let z := restrict q d h
    refine (Patching.square q.w _).trans ?_
    exact (congrArg (atLabel θ.incl) (hE.above z (fun _ => rfl) x r)).trans
      (congrArg (fun m => atLabel θ.incl (atLabel m x)) (q.lift_snd _ _ _))
  start d h := (congrArg (· ≫ α) (hE.start (restrict q d h) (fun _ => rfl))).trans (Category.assoc _ _ _)
  finish d h := (congrArg (· ≫ α) (hE.finish (restrict q d h) (fun _ => rfl))).trans
    (q.lift_fst _ _ _)
  lift_face d h := hE.lift_face (restrict q d h) _
  path_face d h := (congrArg (fun K => Line.post K α)
    (hE.path_face (restrict q d h) (fun _ => rfl))).trans (path_exists q d h).choose_spec.1
  lift_pre d h σ := (hE.lift_pre (restrict q d h) (fun _ => rfl) σ).trans
    (congrArg (fun z => E.lift z (fun _ => rfl)) (restrict_pre q d h σ))
  path_pre d h σ := congrArg (fun K => Line.post K α)
    ((hE.path_pre (restrict q d h) (fun _ => rfl) σ).trans
      (congrArg (fun z => E.path z (fun _ => rfl)) (restrict_pre q d h σ)))

end SquareKit.Cubical.SmoothModes.FiberExtension
