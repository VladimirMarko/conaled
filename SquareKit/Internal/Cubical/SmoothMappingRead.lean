import SquareKit.Internal.Cubical.SmoothFlat
import SquareKit.Internal.Cubical.SmoothSectionSpace

/-! The points of a section space represent maps out of the parameterized
domain. The target can be presented by any pullback square. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mapping
open CategoryTheory Limits IndexedTree Points Presheaf StageFilling SectionSpace
universe u
variable {K : Context.{u}} {A B C M : Ordinary.{u}} {f : A ⟶ δ K} {b : B ⟶ δ K}
    {q : C ⟶ δ K} {r : M ⟶ B} {c : M ⟶ C}

abbrev crisp (S : Over K) : Over (δ K) := Over.mk (delta S.hom)
abbrev points (Y : Over (δ K)) : Over K := Over.mk (Y.hom.app here)

def transpose (S : Over K) (Y : Over (δ K)) : (S ⟶ points Y) ≃ (crisp S ⟶ Y) where
  toFun x := Over.homMk (delta x.left ≫ Flat.eval Y.left) (by
    erw [Category.assoc, Flat.eval_over]
    exact congrArg delta (Over.w x))
  invFun y := Over.homMk (y.left.app here) (NatTrans.congr_app (Over.w y) here)
  left_inv x := by
    apply Over.OverMorphism.ext
    have h := constantMode.adjunction.right_triangle_components Y.left
    erw [constant_unit, Category.id_comp] at h
    exact (congrArg (x.left ≫ ·) h).trans (Category.comp_id _)
  right_inv y := Over.OverMorphism.ext (Flat.raw_eval y.left)

def readMap (S : Over K) (i : A ⟶ B) (l : i ≫ b = f) (h : IsPullback c r q b) :
    (S ⟶ points (space f i r)) ≃
      {y : pullback (delta S.hom) f ⟶ C // y ≫ q = pullback.snd _ _ ≫ f} :=
  ((transpose _ _).trans (read _ _ _ _)).trans {
    toFun := fun y => ⟨y.val ≫ c, by
      erw [Category.assoc, h.w, ← Category.assoc, y.property, Category.assoc, l]
      rfl⟩
    invFun := fun y =>
      let w := h.lift y.val (pullback.snd _ _ ≫ i) (by rw [Category.assoc, l]; exact y.property)
      ⟨w, h.lift_snd _ _ _⟩
    left_inv := fun y => Subtype.ext (h.hom_ext (h.lift_fst _ _ _) ((h.lift_snd _ _ _).trans y.property.symm))
    right_inv := fun y => Subtype.ext (h.lift_fst _ _ _) }

end SquareKit.Cubical.SmoothModes.Mapping
