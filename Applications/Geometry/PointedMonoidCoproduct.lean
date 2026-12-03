import Applications.Geometry.PointedMonoidCategory
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! # Pointed coproducts and integral tensor products

The existing pointed colimit construction and ring-extension adjunction give the
coproduct comparison. Its two structural maps are the actual tensor inclusions.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u v w
namespace PointedMonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The initial pointed monoid has exactly zero and one. -/
def fOne : PointedCommMonCat.{u} := .of (WithZero PUnit.{u + 1})

/-- The unique pointed map from the two-element monoid. -/
def fOneMap (A : PointedCommMonCat.{u}) : fOne ⟶ A :=
  WithZero.lift' (1 : PUnit.{u + 1} →* A)

instance (A : PointedCommMonCat.{u}) : Unique (fOne ⟶ A) where
  default := fOneMap A
  uniq f := by
    apply MonoidWithZeroHom.ext
    intro x
    cases x with
    | none => exact f.map_zero
    | some x =>
      cases x
      change f 1 = fOneMap A 1
      exact f.map_one.trans (fOneMap A).map_one.symm

/-- The affine base object is obtained from an actual initial pointed monoid. -/
def fOneIsInitial : IsInitial fOne.{u} := IsInitial.ofUnique _

/-- Integral extension preserves colimits by its proved adjunction. -/
instance extensionPreservesColimits : PreservesColimitsOfSize.{v, w} extensionFunctor.{u} :=
  adjunction.leftAdjoint_preservesColimits

/-- The extended pointed coproduct is a coproduct in commutative rings. -/
def extendedCoproductIsColimit (A B : PointedCommMonCat.{u}) :
    IsColimit (BinaryCofan.mk
      (extensionFunctor.map (coprod.inl : A ⟶ A ⨿ B))
      (extensionFunctor.map (coprod.inr : B ⟶ A ⨿ B))) :=
  isColimitOfHasBinaryCoproductOfPreservesColimit extensionFunctor A B

/-- Contracted ring extension takes the pointed coproduct to tensor product over ℤ. -/
def coproductTensorIso (A B : PointedCommMonCat.{u}) :
    extensionFunctor.obj (A ⨿ B) ≅ CommRingCat.of (Extension A ⊗[ℤ] Extension B) :=
  (extendedCoproductIsColimit A B).coconePointUniqueUpToIso
    (CommRingCat.coproductCoconeIsColimit (extensionFunctor.obj A) (extensionFunctor.obj B))

/-- The left coproduct map becomes the left tensor inclusion. -/
@[simp] theorem coproductTensorIso_inl (A B : PointedCommMonCat.{u}) :
    extensionFunctor.map (coprod.inl : A ⟶ A ⨿ B) ≫ (coproductTensorIso A B).hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeft (R := ℤ) (S := ℤ)).toRingHom :=
  (extendedCoproductIsColimit A B).comp_coconePointUniqueUpToIso_hom
    (CommRingCat.coproductCoconeIsColimit _ _) ⟨WalkingPair.left⟩

/-- The right coproduct map becomes the right tensor inclusion. -/
@[simp] theorem coproductTensorIso_inr (A B : PointedCommMonCat.{u}) :
    extensionFunctor.map (coprod.inr : B ⟶ A ⨿ B) ≫ (coproductTensorIso A B).hom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℤ)).toRingHom :=
  (extendedCoproductIsColimit A B).comp_coconePointUniqueUpToIso_hom
    (CommRingCat.coproductCoconeIsColimit _ _) ⟨WalkingPair.right⟩

/-- The extension of the initial pointed monoid is the integer ring in the
same carrier universe. -/
def fOneIntegerIso : extensionFunctor.obj fOne.{u} ≅ CommRingCat.of (ULift.{u} ℤ) :=
  (fOneIsInitial.isInitialObj extensionFunctor).uniqueUpToIso CommRingCat.isInitial

/-- The ordinary map on tensor products is the standard algebra tensor map. -/
def tensorMap {A B A' B' : PointedCommMonCat.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    CommRingCat.of (Extension A ⊗[ℤ] Extension B) ⟶
      CommRingCat.of (Extension A' ⊗[ℤ] Extension B') :=
  CommRingCat.ofHom (Algebra.TensorProduct.map (map f).toIntAlgHom (map g).toIntAlgHom).toRingHom

/-- The tensor comparison respects both arbitrary pointed coefficient maps. -/
theorem coproductTensorIso_natural {A B A' B' : PointedCommMonCat.{u}}
    (f : A ⟶ A') (g : B ⟶ B') :
    extensionFunctor.map (coprod.map f g) ≫ (coproductTensorIso A' B').hom =
      (coproductTensorIso A B).hom ≫ tensorMap f g := by
  apply (extendedCoproductIsColimit A B).hom_ext
  rintro ⟨j⟩
  cases j
  · change extensionFunctor.map (coprod.inl : A ⟶ A ⨿ B) ≫ _ = extensionFunctor.map (coprod.inl : A ⟶ A ⨿ B) ≫ _
    rw [← Category.assoc, ← extensionFunctor.map_comp, coprod.inl_map,
      extensionFunctor.map_comp, Category.assoc, coproductTensorIso_inl,
      ← Category.assoc, coproductTensorIso_inl]
    ext a
    simp [tensorMap, extensionFunctor, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.map_tmul]
  · change extensionFunctor.map (coprod.inr : B ⟶ A ⨿ B) ≫ _ = extensionFunctor.map (coprod.inr : B ⟶ A ⨿ B) ≫ _
    rw [← Category.assoc, ← extensionFunctor.map_comp, coprod.inr_map,
      extensionFunctor.map_comp, Category.assoc, coproductTensorIso_inr,
      ← Category.assoc, coproductTensorIso_inr]
    ext b
    simp [tensorMap, extensionFunctor, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.map_tmul]

/-- The tensor comparison sends the left pointed coordinate to its pure tensor. -/
@[simp] theorem coproductTensorIso_inl_unit (A B : PointedCommMonCat.{u}) (a : A) :
    (coproductTensorIso A B).hom.hom (unit (A ⨿ B : PointedCommMonCat) ((coprod.inl : A ⟶ A ⨿ B) a)) =
      unit A a ⊗ₜ[ℤ] (1 : Extension B) := by
  have h := congrArg (fun f => f.hom (unit A a)) (coproductTensorIso_inl A B)
  simpa [extensionFunctor, map_unit, Algebra.TensorProduct.includeLeft_apply, ConcreteCategory.hom] using h

/-- The tensor comparison sends the right pointed coordinate to its pure tensor. -/
@[simp] theorem coproductTensorIso_inr_unit (A B : PointedCommMonCat.{u}) (b : B) :
    (coproductTensorIso A B).hom.hom (unit (A ⨿ B : PointedCommMonCat) ((coprod.inr : B ⟶ A ⨿ B) b)) =
      (1 : Extension A) ⊗ₜ[ℤ] unit B b := by
  have h := congrArg (fun f => f.hom (unit B b)) (coproductTensorIso_inr A B)
  simpa [extensionFunctor, map_unit, Algebra.TensorProduct.includeRight_apply, ConcreteCategory.hom] using h

end PointedMonoidAlgebra
