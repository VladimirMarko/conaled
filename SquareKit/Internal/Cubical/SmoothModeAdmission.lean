import SquareKit.Internal.Cubical.SmoothFlat
import SquareKit.Internal.Cubical.SmoothModeWords
import SquareKit.Internal.Cubical.SmoothFilledUniverse
import SquareKit.Internal.Cubical.SmoothModeSize
import SquareKit.Internal.GeometricDisplay

/-! A native display is filled. A mixed local display carries both
composition and a patch. Their fiber bounds are independent. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mode
open CategoryTheory Limits Presheaf Points StageFilling Internal
universe u v
variable {i j : Mode}

def ambient : (i : Mode) → objects.{u} i ⥤ Ordinary.{u}
  | native => constantMode.inverseImage
  | mixed => 𝟭 _

def Admitted : ∀ {i : Mode} {X : objects.{u} i}, Over X → Type (u+1)
  | native, _, T => { F : Composition (delta T.hom) // F.Lawful }
  | mixed, _, T => LocalOperations T.hom

section
variable {X Y : objects.{u} i} {S : Over X} {T : Over Y} {σ : X ⟶ Y} {m : S.left ⟶ T.left}
abbrev Bounded (T : Over Y) := SmallFibers.{u, v} ((ambient i).map T.hom)


theorem ambient_square (e : IsPullback m S.hom T.hom σ) :
    IsPullback ((ambient i).map m) ((ambient i).map S.hom) ((ambient i).map T.hom)
      ((ambient i).map σ) := by
  cases i
  · exact IsPullback.of_forall_isPullback_app fun _ => e
  · exact e

def pull (e : IsPullback m S.hom T.hom σ) (P : Admitted T) : Admitted S := by
  cases i
  · change { F : Composition (delta T.hom) // F.Lawful } at P
    exact Subtype.mk _ (Composition.pull_lawful P.property (ambient_square e))
  · exact LocalOperations.pull P e

theorem pull_bound (e : IsPullback m S.hom T.hom σ) (h : Bounded.{u, v} T) :
    Bounded.{u, v} S := SmallFibers.pull h (ambient_square e)

end

def stepOps (e : i ⟶ j) {Y : objects.{u} j}
    {T : Over ((step e).inverseImage.obj Y)} (P : Admitted T) :
    Admitted ((step e).direct T) := by
  cases e
  · change LocalOperations T.hom at P
    exact pull (i := native) (T := Over.mk (T.hom.app here)) (constantMode.direct_square T)
      (Subtype.mk _ (Flat.lawful (p := T.hom) P.lawful))
  · change { F : Composition (delta T.hom) // F.Lawful } at P
    exact (Points.operations P.property).pull (pointMode.direct_square T)

theorem step_bound (e : i ⟶ j) {Y : objects.{u} j}
    {T : Over ((step e).inverseImage.obj Y)} (h : Bounded.{u, v} T) :
    Bounded.{u, v} ((step e).direct T) := by
  cases e
  · exact pull_bound (i := native) (T := Over.mk (T.hom.app here)) (constantMode.direct_square T)
      (PointBound.constant (SmallFibers.points h))
  · have k : PointBound.{u, v} T.hom := SmallFibers.points h
    exact fun {_ _} => pull_bound (i := mixed) (T := Over.mk (arrow T.hom)) (pointMode.direct_square T)
      (PointBound.codiscrete k)
end SquareKit.Cubical.SmoothModes.Mode
