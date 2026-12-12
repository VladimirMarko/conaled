import SquareKit.Internal.Cubical.SmoothModeWords
import SquareKit.Internal.Cubical.SmoothQuantify

/-! Exchange a cubical parameter and a fresh coordinate along any mode path. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mode
open CategoryTheory Limits Presheaf
universe u
variable {i j k : Mode}

def times : (m : Mode) → objects.{u} m ⥤ objects.{u} m
  | native => Tiny.times
  | mixed => Interval.times

theorem times_step (e : i ⟶ j) :
    (step.{u} e).inverseImage ⋙ times i = times j ⋙ (step e).inverseImage := by
  cases e <;> rfl

theorem times_action (p : Quiver.Path i j) :
    (action.{u} p).inverseImage ⋙ times i = times j ⋙ (action p).inverseImage := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (step e).inverseImage ⋙ ((action p).inverseImage ⋙ times i) =
      (times _ ⋙ (step e).inverseImage) ⋙ (action p).inverseImage
    rw [ih, ← times_step]
    rfl

variable (p : Quiver.Path i j) {P : objects.{u} j} {A B : Context.{u}}

def change (φ : P ⟶ (fixed j).obj A) :=
  (action p).inverseImage.map φ ≫ (eqToIso (fixed_action p)).hom.app A

def timed (φ : (times j).obj P ⟶ (fixed j).obj A) :=
  (eqToIso (times_action p)).hom.app P ≫ change p φ

theorem change_map (φ : P ⟶ (fixed j).obj A) (f : A ⟶ B) :
    change p (φ ≫ (fixed j).map f) = change p φ ≫ (fixed i).map f := by
  unfold change
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((action p).inverseImage.map φ ≫ ·)
    ((eqToIso (fixed_action p)).hom.naturality f)

theorem change_cons (e : j ⟶ k) {Q : objects.{u} k} (φ : Q ⟶ (fixed k).obj A) :
    change (p.cons e) φ = change p (change (Quiver.Path.nil.cons e) φ) := by
  cases e <;> rfl

theorem timed_cons (e : j ⟶ k) {Q : objects.{u} k} (φ : (times k).obj Q ⟶ (fixed k).obj A) :
    timed (p.cons e) φ = timed p (timed (Quiver.Path.nil.cons e) φ) := by
  unfold timed
  erw [change_cons]
  cases e <;> simp only [eqToIso.hom, eqToHom_app] <;> rfl

def quantify : ∀ {m} {X : objects.{u} m},
    ((times m).obj X ⟶ (fixed m).obj faceContext) → (X ⟶ (fixed m).obj faceContext)
  | native, _, φ => intervalAll φ
  | mixed, _, φ => Interval.quantify φ

theorem quantify_change (φ : (times j).obj P ⟶ (fixed j).obj faceContext) :
    quantify (timed p φ) = change p (quantify φ) := by
  induction p with
  | nil => cases i <;> rfl
  | cons p e ih =>
    refine (congrArg (quantify (X := (action (p.cons e)).inverseImage.obj P)) (timed_cons p e φ)).trans ?_
    refine (ih (timed (Quiver.Path.nil.cons e) φ)).trans ?_
    cases e <;> rfl

/-- In particular take the truth map from the terminal cube to the face lattice. -/
theorem change_square {Q : objects.{u} j} {f : A ⟶ B} {x : Q ⟶ (fixed j).obj A}
    {m : Q ⟶ P} {φ : P ⟶ (fixed j).obj B}
    (h : IsPullback x m ((fixed j).map f) φ) :
    IsPullback (change p x) ((action p).inverseImage.map m) ((fixed i).map f) (change p φ) :=
  (h.map (action p).inverseImage).paste_horiz
    (IsPullback.of_horiz_isIso ⟨((eqToIso (fixed_action p)).hom.naturality f).symm⟩)

theorem change_pre {Q : objects.{u} j} (σ : Q ⟶ P) (φ : P ⟶ (fixed j).obj A) :
    change p (σ ≫ φ) = (action p).inverseImage.map σ ≫ change p φ := by
  unfold change
  rw [Functor.map_comp, Category.assoc]

theorem timed_pre {Q : objects.{u} j} (σ : Q ⟶ P) (φ : (times j).obj P ⟶ (fixed j).obj A) :
    timed p ((times j).map σ ≫ φ) =
      (times i).map ((action p).inverseImage.map σ) ≫ timed p φ := by
  unfold timed
  rw [change_pre, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ change p φ) ((eqToIso (times_action p)).hom.naturality σ).symm

def endpoint : ∀ {m} (X : objects.{u} m), Bool → (X ⟶ (times m).obj X)
  | native, X, b => endpointSub X b
  | mixed, X, b => {
    app S := endpointSub (X.obj S) b
    naturality _ _ _ := rfl }

theorem change_endpoint (φ : (times j).obj P ⟶ (fixed j).obj A) (b : Bool) :
    change p (endpoint P b ≫ φ) = endpoint ((action p).inverseImage.obj P) b ≫ timed p φ := by
  induction p with
  | nil => cases i <;> rfl
  | cons p e ih =>
    erw [change_cons, timed_cons]
    have h := ih (P := (step e).inverseImage.obj P) (timed (Quiver.Path.nil.cons e) φ)
    cases e <;> exact h
end SquareKit.Cubical.SmoothModes.Mode
