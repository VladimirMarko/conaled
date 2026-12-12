import SquareKit.DependentBaseChange
import SquareKit.Internal.Cubical.SmoothModes
import SquareKit.SliceDependentProduct
import SquareKit.ElementFamilies
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Functor.Currying

/-! Dependent products in smooth cubical presheaves. Flatten the two
indices, then use the slice over a presheaf as families on its elements. -/
noncomputable section
set_option warningAsError true
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory
open scoped CategoryTheory.Prod
universe u
variable (W : Ordinary.{u})
local instance : CartesianMonoidalCategory (Over W) := Over.cartesianMonoidalCategory W
@[instance_reducible] def sliceClosed : MonoidalClosed (Over W) := by
  let e := Over.postEquiv (X := W) Functor.currying
  let d := e.trans (ElementFamilies.equivalence _)
  exact cartesianClosedOfEquiv d.symm
attribute [local instance] sliceClosed
variable {W} {A : Ordinary.{u}} (f : A ⟶ W)
def productOver : Over A ⥤ Over W := SliceDependentProduct.pi f
def productAdjunction : Over.pullback f ⊣ productOver f := SliceDependentProduct.adjunction f

/-- Changing the parameter transports the dependent product by the mate
of the pullback comparison. -/
def productBaseChange {D P : Ordinary.{u}} {p : D ⟶ P} {a : D ⟶ A} {g : P ⟶ W}
    (e : IsPullback p a g f) :
    productOver f ⋙ Over.pullback g ≅ Over.pullback a ⋙ productOver p :=
  DependentBaseChange.WithAdjunction.iso e (productAdjunction f) (productAdjunction p)

open Limits
variable {B M : Ordinary.{u}} (i : A ⟶ B) (q : M ⟶ B)
namespace SectionSpace
abbrev space := (productOver f).obj ((Over.pullback i).obj (Over.mk q))
variable (S : Over W)
def displayEquiv :
    ((Over.pullback f).obj S ⟶ (Over.pullback i).obj (Over.mk q)) ≃
      {y : pullback S.hom f ⟶ M // y ≫ q = pullback.snd S.hom f ≫ i} where
  toFun x := ⟨x.left ≫ pullback.fst q i, by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ i) (Over.w x)⟩
  invFun y := Over.homMk (pullback.lift y.val (pullback.snd S.hom f) y.property)
    (pullback.lift_snd _ _ _)
  left_inv x := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans (Over.w x).symm
  right_inv y := Subtype.ext (pullback.lift_fst _ _ _)

/-- Evaluate a parameterized section on the ordinary pullback. -/
def read :
    (S ⟶ space f i q) ≃ {y : pullback S.hom f ⟶ M // y ≫ q = pullback.snd S.hom f ≫ i} :=
  ((productAdjunction f).homEquiv _ _).symm.trans (displayEquiv f i q S)

variable {f i q S} {T : Over W}

theorem read_pre (x : S ⟶ space f i q) (g : T ⟶ S) :
    (read f i q T (g ≫ x)).val = ((Over.pullback f).map g).left ≫ (read f i q S x).val := by
  unfold read
  rw [Equiv.trans_apply, Equiv.trans_apply, Adjunction.homEquiv_naturality_left_symm]
  exact Category.assoc _ _ _

theorem read_along (x : S ⟶ space f i q) (g : T ⟶ S)
    (m : pullback T.hom f ⟶ pullback S.hom f)
    (l : m ≫ pullback.fst S.hom f = pullback.fst T.hom f ≫ g.left)
    (r : m ≫ pullback.snd S.hom f = pullback.snd T.hom f) :
    (read f i q T (g ≫ x)).val = m ≫ (read f i q S x).val := by
  rw [read_pre]
  have e : ((Over.pullback f).map g).left = m := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans l.symm
    · exact (pullback.lift_snd _ _ _).trans r.symm
  rw [e]
end SectionSpace
end SquareKit.Cubical.SmoothModes
