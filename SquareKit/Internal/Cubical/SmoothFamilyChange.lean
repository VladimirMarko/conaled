import SquareKit.Internal.Cubical.SmoothNamedExtension

/-! Compute the map on terms of a family extension after a parameter
change. Both extensions are decoded from the same name. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed
open CategoryTheory Limits IndexedTree Decoding PatchCode
universe u
variable {X T : Ordinary.{u+1}} {i : X ⟶ T} {P : X ⟶ V.{u}} {θ : T ⟶ V.{u}}
    (w : i ≫ θ = P)

abbrev extensionAt (w : i ≫ θ = P) : Extension i (pullback.snd localMap P) where
  code := θ
  total := pullback.fst localMap P
  square := w.symm ▸ IsPullback.of_hasPullback localMap P

theorem extensionAt_returns : (extensionAt w).Returns (decodeName P) :=
  ⟨(extensionAt w).unit_square, w, (extensionAt w).decoded.lift_fst _ _ _⟩

variable {Y Z : Ordinary.{u+1}}
    {j : Y ⟶ Z} {m : Y ⟶ X} {n : Z ⟶ T}
    (e : IsPullback j m n i)

def under (f : Y ⟶ X) (P : X ⟶ V.{u}) :=
  (IsPullback.of_hasPullback localMap P).lift (pullback.fst localMap (f ≫ P))
    (pullback.snd _ _ ≫ f)
    ((pullback.condition (f := localMap) (g := f ≫ P)).trans (Category.assoc _ _ _).symm)

theorem under_square (f : Y ⟶ X) (P : X ⟶ V.{u}) :
    IsPullback (under f P) (pullback.snd localMap (f ≫ P)) (pullback.snd localMap P) f :=
  (IsPullback.of_hasPullback localMap (f ≫ P)).of_right' (IsPullback.of_hasPullback localMap P)

theorem front_under (f : Y ⟶ X) (P : X ⟶ V.{u}) :
    under f P ≫ pullback.fst localMap P = pullback.fst localMap (f ≫ P) :=
  (IsPullback.of_hasPullback localMap P).lift_fst _ _ _

include e in
theorem leaf_under (a : j ≫ n ≫ θ = m ≫ P) :
    (extensionAt a).unit ≫ under n θ = under m P ≫ (extensionAt w).unit := by
  apply pullback.hom_ext
  · have l : (extensionAt a).unit ≫ pullback.fst localMap (n ≫ θ) = pullback.fst localMap (m ≫ P) :=
      (extensionAt_returns a).map
    have r : (extensionAt w).unit ≫ pullback.fst localMap θ = pullback.fst localMap P :=
      (extensionAt_returns w).map
    rw [Category.assoc, front_under, l, Category.assoc, r, front_under]
  · have l : (extensionAt a).unit ≫ pullback.snd localMap (n ≫ θ) = pullback.snd localMap (m ≫ P) ≫ j :=
      (extensionAt a).unit_square.w
    have r : (extensionAt w).unit ≫ pullback.snd localMap θ = pullback.snd localMap P ≫ i :=
      (extensionAt w).unit_square.w
    rw [Category.assoc, (under_square n θ).w, ← Category.assoc, l, Category.assoc, e.w,
      Category.assoc (under m P), r, ← Category.assoc (under m P), (under_square m P).w,
      Category.assoc]
/-- Comparison of both decoder units at a change of family parameters. -/
structure FamilyChange (w : i ≫ θ = P) (e : IsPullback j m n i) (a : j ≫ n ≫ θ = m ≫ P) : Prop where
  before : (extensionAt w).Returns (decodeName P)
  after : (extensionAt a).Returns (decodeName (m ≫ P))
  term : (extensionAt a).unit ≫ under n θ = under m P ≫ (extensionAt w).unit

theorem family_change (a : j ≫ n ≫ θ = m ≫ P) : FamilyChange w e a :=
  ⟨extensionAt_returns w, extensionAt_returns a, leaf_under w e a⟩

end SquareKit.Cubical.SmoothModes.Mixed
