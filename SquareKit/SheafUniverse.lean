import SquareKit.SheafPredicate

/-! Universe lifting preserves closed predicates and their local existential images. -/
noncomputable section
namespace SquareKit.SheafUniverse
open CategoryTheory Opposite
universe u v w w'
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B : Sheaf J (Type w)}

def up (A : Sheaf J (Type w)) : Sheaf J (Type (max w w')) :=
  ⟨A.obj ⋙ uliftFunctor.{w'}, (isSheaf_iff_isSheaf_of_type _ _).mpr
    ((Presieve.isSheaf_comp_uliftFunctor_iff J).mpr ((isSheaf_iff_isSheaf_of_type _ _).mp A.property))⟩

def map (f : A ⟶ B) : up.{u, v, w, w'} A ⟶ up B := ⟨Functor.whiskerRight f.hom uliftFunctor⟩

def predicate (P : Subfunctor A.obj) : Subfunctor (up.{u, v, w, w'} A).obj where
  obj U := {x | P.obj U x.down}
  map f _ h := P.map f h

theorem predicate_closed (P : Subfunctor A.obj) (hP : SheafPredicate.Closed P) :
    SheafPredicate.Closed (predicate.{u, v, w, w'} P) := by
  apply (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).mp (up A).property)).mpr
  intro U x hx
  exact (Subfunctor.isSheaf_iff P ((isSheaf_iff_isSheaf_of_type _ _).mp A.property)).mp hP U x.down hx

theorem predicate_preimage (P : Subfunctor B.obj) (f : A ⟶ B) :
    predicate.{u, v, w, w'} (P.preimage f.hom) = (predicate P).preimage (map f).hom := rfl

theorem predicate_sheafify (P : Subfunctor A.obj) :
    predicate.{u, v, w, w'} (P.sheafify J) = (predicate P).sheafify J := rfl

theorem predicate_image (P : Subfunctor A.obj) (f : A ⟶ B) :
    predicate.{u, v, w, w'} (SheafImage.localImage P f) =
      SheafImage.localImage (predicate P) (map f) := by
  rw [SheafImage.localImage, predicate_sheafify, SheafImage.localImage]
  congr 1
  ext U b
  constructor
  · rintro ⟨a, ha, he⟩
    exact ⟨ULift.up a, ha, ULift.ext he⟩
  · rintro ⟨a, ha, he⟩
    exact ⟨a.down, ha, congrArg ULift.down he⟩

def downPredicate (P : Subfunctor (up.{u, v, w, w'} A).obj) : Subfunctor A.obj where
  obj U := {a | P.obj U (ULift.up a)}
  map f _ h := P.map f h

theorem downPredicate_up (P : Subfunctor A.obj) :
    downPredicate (predicate.{u, v, w, w'} P) = P := rfl

theorem up_downPredicate (P : Subfunctor (up.{u, v, w, w'} A).obj) :
    predicate (downPredicate P) = P := rfl

theorem downPredicate_closed (P : Subfunctor (up.{u, v, w, w'} A).obj)
    (hP : SheafPredicate.Closed P) : SheafPredicate.Closed (downPredicate P) := by
  apply (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).mp A.property)).mpr
  intro U x hx
  exact (Subfunctor.isSheaf_iff P ((isSheaf_iff_isSheaf_of_type _ _).mp (up A).property)).mp hP U (ULift.up x) hx

end SquareKit.SheafUniverse
