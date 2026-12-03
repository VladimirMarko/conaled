import Applications.Geometry.PointedMonoidAffineSpace
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-! # Split pointed-monoid tori

The character lattice is finitely supported integer tuples. Its pointed group
algebra recovers the ordinary integral group algebra.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits PointedMonoidAlgebra
universe u v
namespace PointedMonoidScheme.Scheme

/-- The intrinsic scheme products define their native cartesian monoidal structure. -/
instance cartesianMonoidalCategory : CartesianMonoidalCategory PointedMonoidScheme.Scheme.{u} := by
  letI := hasFiniteProducts_of_has_binary_and_terminal (C := PointedMonoidScheme.Scheme.{u})
  exact CartesianMonoidalCategory.ofHasFiniteProducts

@[simp] theorem cartesian_fst (X Y : PointedMonoidScheme.Scheme.{u}) :
    CartesianMonoidalCategory.fst X Y = (prod.fst : X ⨯ Y ⟶ X) := rfl

@[simp] theorem cartesian_snd (X Y : PointedMonoidScheme.Scheme.{u}) :
    CartesianMonoidalCategory.snd X Y = (prod.snd : X ⨯ Y ⟶ Y) := rfl

end PointedMonoidScheme.Scheme

namespace PointedMonoidTorus
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The pointed character group of the split torus. -/
abbrev Characters (ι : Type u) := WithZero (Multiplicative (ι →₀ ℤ))

/-- A standard character. -/
def character {ι : Type u} (i : ι) : Characters ι :=
  (Multiplicative.ofAdd (Finsupp.single i 1) : Multiplicative (ι →₀ ℤ))

/-- Maps from the character monoid classify tuples of units, even in a target
with zero divisors or in the trivial target. -/
def homEquiv (ι : Type u) (M : Type v) [CommMonoidWithZero M] :
    (Characters ι →*₀ M) ≃ (ι → Mˣ) :=
  WithZero.lift'.symm.trans <|
    MonoidHom.toHomUnitsMulEquiv.toEquiv.trans <|
      AddMonoidHom.toMultiplicativeLeft.symm.trans <|
        Finsupp.liftAddHom.toEquiv.symm.trans <|
          (Equiv.piCongrRight fun _ => (zmultiplesHom (Additive Mˣ)).symm).trans <|
            Equiv.piCongrRight fun _ => Additive.toMul

@[simp] theorem homEquiv_apply_val {ι : Type u} {M : Type v} [CommMonoidWithZero M]
    (f : Characters ι →*₀ M) (i : ι) : (homEquiv ι M f i : M) = f (character i) := rfl

@[simp] theorem homEquiv_symm_character {ι : Type u} {M : Type v}
    [CommMonoidWithZero M] (x : ι → Mˣ) (i : ι) :
    (homEquiv ι M).symm x (character i) = (x i : M) :=
by
  rw [← homEquiv_apply_val, Equiv.apply_symm_apply]

@[ext] theorem hom_ext {ι : Type u} {M : Type v} [CommMonoidWithZero M]
    {f g : Characters ι →*₀ M} (h : ∀ i, f (character i) = g (character i)) : f = g := by
  apply (homEquiv ι M).injective
  funext i
  exact Units.ext (h i)

/-- Every nonzero character monomial is a unit. -/
theorem isUnit_iff_ne_zero {ι : Type u} (x : Characters ι) : IsUnit x ↔ x ≠ 0 :=
  _root_.isUnit_iff_ne_zero

/-- Units retain precisely their integer exponent tuples. -/
def unitsEquiv (ι : Type u) : (Characters ι)ˣ ≃* Multiplicative (ι →₀ ℤ) :=
  WithZero.unitsWithZeroEquiv

/-- Integral group algebra recovery for the torus character lattice. -/
def groupAlgebraEquiv (ι : Type u) :
    Extension (Characters ι) ≃+* AddMonoidAlgebra ℤ (ι →₀ ℤ) :=
  (withZeroEquiv (Multiplicative (ι →₀ ℤ))).trans
    (AddMonoidAlgebra.toMultiplicative ℤ (ι →₀ ℤ)).symm

@[simp] theorem groupAlgebraEquiv_character {ι : Type u} (i : ι) :
    groupAlgebraEquiv ι (unit (Characters ι) (character i)) =
      AddMonoidAlgebra.single (Finsupp.single i 1) 1 := by
  apply (AddMonoidAlgebra.toMultiplicative ℤ (ι →₀ ℤ)).injective
  simp [groupAlgebraEquiv, character, AddMonoidAlgebra.toMultiplicative_single, MonoidAlgebra.of]

/-- The intrinsic split torus. -/
abbrev space (ι : Type u) : PointedMonoidScheme.Scheme.{u} :=
  PointedMonoidScheme.Scheme.affine (.of (Characters ι))

/-- Affine test points are tuples of units. -/
def affinePoints (ι : Type u) (A : PointedCommMonCat.{u}) :
    (PointedMonoidScheme.Scheme.affine A ⟶ space ι) ≃ (ι → Aˣ) :=
  (PointedMonoidScheme.Scheme.affineHomEquiv (.of (Characters ι)) A).symm.trans
    (homEquiv ι A)

/-- The ordinary split torus is the spectrum of its integral character algebra. -/
def extensionIso (ι : Type u) :
    PointedMonoidAtlasExtension.extension (space ι) ≅
      AlgebraicGeometry.Spec (.of (AddMonoidAlgebra ℤ (ι →₀ ℤ))) :=
  PointedMonoidAtlasExtension.affineComparison (.of (Characters ι)) ≪≫
    AlgebraicGeometry.Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (groupAlgebraEquiv ι)).symm.op

/-- The character inclusion sends each affine coordinate to the same torus character. -/
def coordinateInclusion (ι : Type u) : PointedMonoidAffineSpace.Coordinates ι →*₀ Characters ι :=
  (PointedMonoidAffineSpace.homEquiv ι (Characters ι)).symm character

@[simp] theorem coordinateInclusion_coordinate {ι : Type u} (i : ι) :
    coordinateInclusion ι (PointedMonoidAffineSpace.coordinate i) = character i :=
  PointedMonoidAffineSpace.homEquiv_symm_coordinate _ _

/-- The canonical morphism from the torus to affine space. -/
def toAffineSpace (ι : Type u) : space ι ⟶ PointedMonoidAffineSpace.space ι :=
  PointedMonoidScheme.Scheme.affineMap (coordinateInclusion ι)

open PointedMonoidScheme.Scheme

/-- The standard character as a unit, retaining its exponent. -/
def characterUnit {ι : Type u} (i : ι) : (Characters ι)ˣ :=
  (unitsEquiv ι).symm (Multiplicative.ofAdd (Finsupp.single i 1))

@[simp] theorem characterUnit_val {ι : Type u} (i : ι) :
    (characterUnit i : Characters ι) = character i := rfl

@[simp] theorem affinePoints_map {ι : Type u} {A : PointedCommMonCat.{u}}
    (f : Characters ι →*₀ A) : affinePoints ι A (affineMap f) = homEquiv ι A f := by
  exact congrArg (homEquiv ι A) ((affineHomEquiv (.of (Characters ι)) A).symm_apply_apply f)

/-- Point coordinates commute with pullback along every affine test morphism. -/
theorem affinePoints_comp {ι : Type u} {A B : PointedCommMonCat.{u}}
    (f : affine A ⟶ affine B) (g : affine B ⟶ space ι) (i : ι) :
    affinePoints ι A (f ≫ g) i =
      Units.map ((affineHomEquiv B A).symm f).toMonoidHom (affinePoints ι B g i) := by
  obtain ⟨f, rfl⟩ := (affineHomEquiv B A).surjective f
  obtain ⟨g, rfl⟩ := (affineHomEquiv (.of (Characters ι)) B).surjective g
  change affinePoints ι A (affineMap f ≫ affineMap g) i = _
  rw [← affineMap_comp, affinePoints_map]
  simp only [Equiv.symm_apply_apply, affinePoints, Equiv.trans_apply]
  change homEquiv ι A (g ≫ f) i = Units.map f.toMonoidHom (homEquiv ι B g i)
  apply Units.ext
  rfl

/-- Equality of torus-valued maps can be checked on affine test schemes. -/
theorem morphism_ext {ι : Type u} {X : PointedMonoidScheme.Scheme.{u}}
    {f g : X ⟶ space ι}
    (h : ∀ (A : PointedCommMonCat.{u}) (q : affine A ⟶ X),
      affinePoints ι A (q ≫ f) = affinePoints ι A (q ≫ g)) : f = g := by
  apply cover_hom_ext
    (fun i : PointedMonoidAtlasExtension.Chart X => affine i.monoid) X
    affineChart (affineChart_cover X)
  intro i
  exact (affinePoints ι i.monoid).injective (h _ _)

/-- The character comultiplication sends each coordinate to the product of its two copies. -/
def comultiplication (ι : Type u) :
    (.of (Characters ι) : PointedCommMonCat.{u}) ⟶
      (.of (Characters ι) ⨿ .of (Characters ι) : PointedCommMonCat.{u}) :=
  (homEquiv ι _).symm fun i =>
    Units.map (coprod.inl : (.of (Characters ι) : PointedCommMonCat) ⟶
      (.of (Characters ι) ⨿ .of (Characters ι))).toMonoidHom (characterUnit i) *
    Units.map (coprod.inr : (.of (Characters ι) : PointedCommMonCat) ⟶
      (.of (Characters ι) ⨿ .of (Characters ι))).toMonoidHom (characterUnit i)

/-- Torus multiplication on the actual categorical product. -/
def multiplication (ι : Type u) : space ι ⨯ space ι ⟶ space ι :=
  pairToAffine prod.fst prod.snd ≫ affineMap (comultiplication ι)

/-- Inversion is the character-lattice sign change. -/
def inversion (ι : Type u) : space ι ⟶ space ι :=
  affineMap ((homEquiv ι (Characters ι)).symm fun i => (characterUnit i)⁻¹)

/-- The identity point evaluates every character to one. -/
def identityPoint (ι : Type u) : baseScheme ⟶ space ι :=
  affineMap ((homEquiv ι fOne).symm fun _ => 1)

/-- Multiplication has the expected coordinate values on every affine test scheme. -/
@[simp] theorem affinePoints_multiplication {ι : Type u} {A : PointedCommMonCat.{u}}
    (q : affine A ⟶ space ι ⨯ space ι) (i : ι) :
    affinePoints ι A (q ≫ multiplication ι) i =
      affinePoints ι A (q ≫ prod.fst) i * affinePoints ι A (q ≫ prod.snd) i := by
  have h : q ≫ pairToAffine (prod.fst : space ι ⨯ space ι ⟶ space ι) prod.snd =
      affinePair (q ≫ prod.fst) (q ≫ prod.snd) := by
    apply affineProduct_hom_ext <;> simp
  rw [multiplication, ← Category.assoc, h, affinePair, ← affineMap_comp, affinePoints_map]
  let f := (affineHomEquiv (.of (Characters ι)) A).symm (q ≫ prod.fst)
  let g := (affineHomEquiv (.of (Characters ι)) A).symm (q ≫ prod.snd)
  apply Units.ext
  change (coprod.desc f g) (comultiplication ι (character i)) = _
  have hc : comultiplication ι (character i) =
      (coprod.inl : (.of (Characters ι) : PointedCommMonCat) ⟶
        (.of (Characters ι) ⨿ .of (Characters ι))) (character i) *
      (coprod.inr : (.of (Characters ι) : PointedCommMonCat) ⟶
        (.of (Characters ι) ⨿ .of (Characters ι))) (character i) :=
    homEquiv_symm_character _ i
  rw [hc, map_mul]
  change ((coprod.inl : (.of (Characters ι) : PointedCommMonCat) ⟶
    (.of (Characters ι) ⨿ .of (Characters ι))) ≫ coprod.desc f g) (character i) *
    ((coprod.inr : (.of (Characters ι) : PointedCommMonCat) ⟶
    (.of (Characters ι) ⨿ .of (Characters ι))) ≫ coprod.desc f g) (character i) = _
  rw [coprod.inl_desc, coprod.inr_desc]
  rfl

@[simp] theorem affinePoints_inversion {ι : Type u} {A : PointedCommMonCat.{u}}
    (q : affine A ⟶ space ι) (i : ι) :
    affinePoints ι A (q ≫ inversion ι) i = (affinePoints ι A q i)⁻¹ := by
  rw [inversion, affinePoints_comp, affinePoints_map, Equiv.apply_symm_apply, map_inv]
  congr 1

@[simp] theorem affinePoints_identity {ι : Type u} {A : PointedCommMonCat.{u}}
    (q : affine A ⟶ baseScheme) (i : ι) :
    affinePoints ι A (q ≫ identityPoint ι) i = 1 := by
  rw [identityPoint, affinePoints_comp, affinePoints_map, Equiv.apply_symm_apply, map_one]

/-- Associativity as an equality of actual scheme morphisms, with arbitrary source. -/
theorem multiplication_assoc {ι : Type u} {X : PointedMonoidScheme.Scheme.{u}}
    (f g h : X ⟶ space ι) :
    prod.lift (prod.lift f g ≫ multiplication ι) h ≫ multiplication ι =
      prod.lift f (prod.lift g h ≫ multiplication ι) ≫ multiplication ι := by
  apply morphism_ext
  intro A q
  funext i
  simp only [← Category.assoc]
  simp only [affinePoints_multiplication]
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd]
  simp only [← Category.assoc]
  simp only [affinePoints_multiplication]
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd, mul_assoc]

@[simp] theorem identity_multiplication {ι : Type u} {X : PointedMonoidScheme.Scheme.{u}}
    (f : X ⟶ space ι) :
    prod.lift (toBase X ≫ identityPoint ι) f ≫ multiplication ι = f := by
  apply morphism_ext
  intro A q
  funext i
  simp only [← Category.assoc]
  simp only [affinePoints_multiplication]
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd]
  rw [← Category.assoc, affinePoints_identity, one_mul]

@[simp] theorem multiplication_identity {ι : Type u} {X : PointedMonoidScheme.Scheme.{u}}
    (f : X ⟶ space ι) :
    prod.lift f (toBase X ≫ identityPoint ι) ≫ multiplication ι = f := by
  apply morphism_ext
  intro A q
  funext i
  simp only [← Category.assoc]
  simp only [affinePoints_multiplication]
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd]
  rw [← Category.assoc, affinePoints_identity, mul_one]

@[simp] theorem inversion_multiplication {ι : Type u} {X : PointedMonoidScheme.Scheme.{u}}
    (f : X ⟶ space ι) :
    prod.lift (f ≫ inversion ι) f ≫ multiplication ι = toBase X ≫ identityPoint ι := by
  apply morphism_ext
  intro A q
  funext i
  simp only [← Category.assoc]
  simp only [affinePoints_multiplication, affinePoints_identity]
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd]
  rw [← Category.assoc, affinePoints_inversion, inv_mul_cancel]

/-- The split torus is a group object in the intrinsic scheme category. -/
instance groupObject (ι : Type u) : GrpObj (space ι) where
  one := toBase _ ≫ identityPoint ι
  mul := multiplication ι
  inv := inversion ι
  one_mul := by
    apply morphism_ext
    intro A q
    funext i
    simp only [← Category.assoc, affinePoints_multiplication]
    simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.leftUnitor_hom]
    simp only [← Category.assoc, affinePoints_identity, one_mul]
  mul_one := by
    apply morphism_ext
    intro A q
    funext i
    simp only [← Category.assoc, affinePoints_multiplication]
    simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.rightUnitor_hom]
    simp only [← Category.assoc, affinePoints_identity, mul_one]
  mul_assoc := by
    apply morphism_ext
    intro A q
    funext i
    simp only [← Category.assoc, affinePoints_multiplication]
    simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd]
    simp only [← Category.assoc, affinePoints_multiplication]
    simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.associator_hom_fst,
      CartesianMonoidalCategory.associator_hom_snd_fst,
      CartesianMonoidalCategory.associator_hom_snd_snd, mul_assoc]
  left_inv := by
    apply morphism_ext
    intro A q
    funext i
    simp only [← Category.assoc, affinePoints_multiplication]
    simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    simp only [← Category.assoc, affinePoints_inversion, affinePoints_identity, inv_mul_cancel]
  right_inv := by
    apply morphism_ext
    intro A q
    funext i
    simp only [← Category.assoc, affinePoints_multiplication]
    simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd, Category.comp_id]
    simp only [← Category.assoc, affinePoints_inversion, affinePoints_identity, mul_inv_cancel]

/-- Scaling coaction on affine coordinates. -/
def coaction (ι : Type u) :
    PointedMonoidAffineSpace.Coordinates ι →*₀
      (.of (Characters ι) ⨿ .of (PointedMonoidAffineSpace.Coordinates ι) : PointedCommMonCat.{u}) :=
  (PointedMonoidAffineSpace.homEquiv ι _).symm fun i =>
    (coprod.inl : (.of (Characters ι) : PointedCommMonCat) ⟶
      (.of (Characters ι) ⨿ .of (PointedMonoidAffineSpace.Coordinates ι))) (character i) *
    (coprod.inr : (.of (PointedMonoidAffineSpace.Coordinates ι) : PointedCommMonCat) ⟶
      (.of (Characters ι) ⨿ .of (PointedMonoidAffineSpace.Coordinates ι)))
      (PointedMonoidAffineSpace.coordinate i)

/-- Coordinate scaling by the torus, on the actual categorical product. -/
def scaling (ι : Type u) :
    space ι ⨯ PointedMonoidAffineSpace.space ι ⟶ PointedMonoidAffineSpace.space ι :=
  pairToAffine prod.fst prod.snd ≫ affineMap (coaction ι)

@[simp] theorem affinePoints_scaling {ι : Type u} {A : PointedCommMonCat.{u}}
    (q : affine A ⟶ space ι ⨯ PointedMonoidAffineSpace.space ι) (i : ι) :
    PointedMonoidAffineSpace.affinePoints ι A (q ≫ scaling ι) i =
      (affinePoints ι A (q ≫ prod.fst) i : A) *
        PointedMonoidAffineSpace.affinePoints ι A (q ≫ prod.snd) i := by
  have h : q ≫ pairToAffine (prod.fst : space ι ⨯ PointedMonoidAffineSpace.space ι ⟶ space ι)
      prod.snd = affinePair (q ≫ prod.fst) (q ≫ prod.snd) := by
    apply affineProduct_hom_ext <;> simp
  rw [scaling, ← Category.assoc, h, affinePair, ← affineMap_comp,
    PointedMonoidAffineSpace.affinePoints_map]
  let f := (affineHomEquiv (.of (Characters ι)) A).symm (q ≫ prod.fst)
  let g := (affineHomEquiv (.of (PointedMonoidAffineSpace.Coordinates ι)) A).symm (q ≫ prod.snd)
  change (coprod.desc f g) (coaction ι (PointedMonoidAffineSpace.coordinate i)) = _
  rw [coaction, PointedMonoidAffineSpace.homEquiv_symm_coordinate, map_mul]
  change ((coprod.inl : (.of (Characters ι) : PointedCommMonCat) ⟶
    (.of (Characters ι) ⨿ .of (PointedMonoidAffineSpace.Coordinates ι))) ≫ coprod.desc f g)
      (character i) *
    ((coprod.inr : (.of (PointedMonoidAffineSpace.Coordinates ι) : PointedCommMonCat) ⟶
    (.of (Characters ι) ⨿ .of (PointedMonoidAffineSpace.Coordinates ι))) ≫ coprod.desc f g)
      (PointedMonoidAffineSpace.coordinate i) = _
  rw [coprod.inl_desc, coprod.inr_desc]
  rfl

/-- The torus acts on affine space through the native module-object interface. -/
instance scalingAction (ι : Type u) : ModObj (space ι) (PointedMonoidAffineSpace.space ι) where
  smul := scaling ι
  one_smul := by
    apply PointedMonoidAffineSpace.morphism_ext
    intro A q
    funext i
    change PointedMonoidAffineSpace.affinePoints ι A
      (q ≫ MonoidalCategory.whiskerRight (toBase _ ≫ identityPoint ι) _ ≫ scaling ι) i =
      PointedMonoidAffineSpace.affinePoints ι A
        (q ≫ (MonoidalCategory.leftUnitor _).hom) i
    simp only [← Category.assoc, affinePoints_scaling]
    simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.leftUnitor_hom]
    simp only [← Category.assoc, affinePoints_identity, Units.val_one, one_mul]
  mul_smul := by
    apply PointedMonoidAffineSpace.morphism_ext
    intro A q
    funext i
    change PointedMonoidAffineSpace.affinePoints ι A
      (q ≫ MonoidalCategory.whiskerRight (multiplication ι) _ ≫ scaling ι) i =
      PointedMonoidAffineSpace.affinePoints ι A
        (q ≫ (MonoidalCategory.associator _ _ _).hom ≫
          MonoidalCategory.whiskerLeft _ (scaling ι) ≫ scaling ι) i
    simp only [← Category.assoc, affinePoints_scaling]
    simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.whiskerRight_fst, CartesianMonoidalCategory.whiskerRight_snd,
      CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd]
    simp only [← Category.assoc, affinePoints_multiplication, affinePoints_scaling]
    simp only [Category.assoc, ← cartesian_fst, ← cartesian_snd,
      CartesianMonoidalCategory.associator_hom_fst,
      CartesianMonoidalCategory.associator_hom_snd_fst,
      CartesianMonoidalCategory.associator_hom_snd_snd, Units.val_mul, mul_assoc]
    rfl

open scoped TensorProduct

/-- Extending the scaling coaction gives the usual pure tensor of character and coordinate. -/
theorem coaction_tensor_coordinate {ι : Type u} (i : ι) :
    (coproductTensorIso (.of (Characters ι)) (.of (PointedMonoidAffineSpace.Coordinates ι))).hom.hom
      (PointedMonoidAlgebra.map (coaction ι)
        (unit (PointedMonoidAffineSpace.Coordinates ι) (PointedMonoidAffineSpace.coordinate i))) =
      unit (Characters ι) (character i) ⊗ₜ[ℤ]
        unit (PointedMonoidAffineSpace.Coordinates ι) (PointedMonoidAffineSpace.coordinate i) := by
  rw [map_unit, coaction, PointedMonoidAffineSpace.homEquiv_symm_coordinate, map_mul, map_mul,
    coproductTensorIso_inl_unit, coproductTensorIso_inr_unit]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Extending torus multiplication gives the ordinary character comultiplication. -/
theorem comultiplication_tensor_character {ι : Type u} (i : ι) :
    (coproductTensorIso (.of (Characters ι)) (.of (Characters ι))).hom.hom
      (PointedMonoidAlgebra.map (comultiplication ι) (unit (Characters ι) (character i))) =
      unit (Characters ι) (character i) ⊗ₜ[ℤ] unit (Characters ι) (character i) := by
  have hc : comultiplication ι (character i) =
      (coprod.inl : (.of (Characters ι) : PointedCommMonCat) ⟶
        (.of (Characters ι) ⨿ .of (Characters ι))) (character i) *
      (coprod.inr : (.of (Characters ι) : PointedCommMonCat) ⟶
        (.of (Characters ι) ⨿ .of (Characters ι))) (character i) :=
    homEquiv_symm_character _ i
  change (comultiplication ι : Characters ι →*₀ _) (character i) = _ at hc
  dsimp only [ConcreteCategory.hom] at hc
  have hl := coproductTensorIso_inl_unit (.of (Characters ι)) (.of (Characters ι)) (character i)
  have hr := coproductTensorIso_inr_unit (.of (Characters ι)) (.of (Characters ι)) (character i)
  dsimp only [ConcreteCategory.hom] at hl hr
  rw [map_unit, hc, map_mul, map_mul, hl, hr]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The zero-coordinate torus is the terminal scheme. -/
def zeroIsTerminal (ι : Type u) [IsEmpty ι] : IsTerminal (space ι) :=
  IsTerminal.ofUniqueHom (fun X => toBase X ≫ identityPoint ι)
    (fun _ _ => morphism_ext (fun _ _ => funext fun i => isEmptyElim i))

/-- A single character recovers the existing named Laurent pointed monoid. -/
def rankOneCharactersIso {ι : Type} [Subsingleton ι] (i : ι) :
    (.of (Characters ι) : PointedCommMonCat) ≅ .of Laurent where
  hom := (homEquiv ι Laurent).symm fun _ => (WithZero.unitsWithZeroEquiv).symm
    (Multiplicative.ofAdd (1 : ℤ))
  inv := (laurentHomEquiv (Characters ι)).symm (characterUnit i)
  hom_inv_id := by
    apply hom_ext
    intro j
    change (laurentHomEquiv (Characters ι)).symm (characterUnit i)
      ((homEquiv ι Laurent).symm _ (character j)) = character j
    rw [homEquiv_symm_character]
    change (laurentHomEquiv (Characters ι)).symm (characterUnit i) laurentGenerator = character j
    rw [laurentHomEquiv_symm_generator, characterUnit_val]
    exact congrArg character (Subsingleton.elim i j)
  inv_hom_id := by
    apply (laurentHomEquiv Laurent).injective
    apply Units.ext
    change (homEquiv ι Laurent).symm _
      ((laurentHomEquiv (Characters ι)).symm (characterUnit i) laurentGenerator) = laurentGenerator
    rw [laurentHomEquiv_symm_generator, characterUnit_val, homEquiv_symm_character]
    rfl

/-- The one-coordinate torus is the existing affine Laurent scheme. -/
def rankOneIso {ι : Type} [Subsingleton ι] (i : ι) :
    space ι ≅ affine (.of Laurent) :=
  (spec.mapIso (rankOneCharactersIso i).op).symm

end PointedMonoidTorus

namespace PointedMonoidAtlasExtension
open PointedMonoidScheme.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The ordinary affine operation induced by a pointed co-operation, using the
ordinary spectrum product universal property. -/
def ordinaryAffineOperation {A B C : PointedCommMonCat.{u}} (f : C ⟶ A ⨿ B) :
    PointedMonoidBaseExtension.affine A ⨯ PointedMonoidBaseExtension.affine B ⟶
      PointedMonoidBaseExtension.affine C :=
  (ordinaryAffineProductIsLimit A B).lift (BinaryFan.mk prod.fst prod.snd) ≫
    PointedMonoidBaseExtension.affineMap f

/-- Extension of an affine operation agrees with the independently constructed
ordinary Spec operation, through the product and affine comparisons. -/
theorem map_affineOperation {A B C : PointedCommMonCat.{u}} (f : C ⟶ A ⨿ B) :
    map (pairToAffine (prod.fst : affine A ⨯ affine B ⟶ affine A) prod.snd ≫ affineMap f) ≫
        (affineComparison C).hom =
      (productComparisonIso (affine A) (affine B)).hom ≫
        prod.map (affineComparison A).hom (affineComparison B).hom ≫ ordinaryAffineOperation f := by
  let k := (productComparisonIso (affine A) (affine B)).hom ≫
    prod.map (affineComparison A).hom (affineComparison B).hom
  have h : map (pairToAffine (prod.fst : affine A ⨯ affine B ⟶ affine A) prod.snd) ≫
      (affineComparison (A ⨿ B)).hom =
      k ≫ (ordinaryAffineProductIsLimit A B).lift (BinaryFan.mk prod.fst prod.snd) := by
    apply (ordinaryAffineProductIsLimit A B).hom_ext
    rintro ⟨j⟩
    cases j
    · change (_ ≫ _) ≫ PointedMonoidBaseExtension.affineMap (coprod.inl : A ⟶ A ⨿ B) = _
      rw [Category.assoc, ← affineComparison_natural, ← Category.assoc, ← map_comp,
        ← affineProductFst, pairToAffine_fst]
      simp only [Category.assoc, (ordinaryAffineProductIsLimit A B).fac]
      simp [k]
      rw [← Category.assoc, productComparisonIso_fst]
    · change (_ ≫ _) ≫ PointedMonoidBaseExtension.affineMap (coprod.inr : B ⟶ A ⨿ B) = _
      rw [Category.assoc, ← affineComparison_natural, ← Category.assoc, ← map_comp,
        ← affineProductSnd, pairToAffine_snd]
      simp only [Category.assoc, (ordinaryAffineProductIsLimit A B).fac]
      simp [k]
      rw [← Category.assoc, productComparisonIso_snd]
  rw [map_comp, Category.assoc, affineComparison_natural, ← Category.assoc, h]
  simp only [ordinaryAffineOperation, k, Category.assoc]

end PointedMonoidAtlasExtension

namespace PointedMonoidTorus
open PointedMonoidScheme.Scheme PointedMonoidAtlasExtension
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The independently constructed ordinary torus multiplication. -/
def ordinaryMultiplication (ι : Type u) :=
  ordinaryAffineOperation (comultiplication ι)

/-- The independently constructed ordinary coordinate scaling action. -/
def ordinaryScaling (ι : Type u) := ordinaryAffineOperation (A := .of (Characters ι))
  (B := .of (PointedMonoidAffineSpace.Coordinates ι))
  (C := .of (PointedMonoidAffineSpace.Coordinates ι)) (coaction ι)

/-- Global extension preserves torus multiplication through the canonical comparisons. -/
theorem extension_multiplication (ι : Type u) :
    PointedMonoidAtlasExtension.map (multiplication ι) ≫
        (affineComparison (.of (Characters ι))).hom =
      (productComparisonIso (space ι) (space ι)).hom ≫
        prod.map (affineComparison (.of (Characters ι))).hom
          (affineComparison (.of (Characters ι))).hom ≫ ordinaryMultiplication ι :=
  map_affineOperation (comultiplication ι)

/-- Global extension preserves coordinate scaling through the canonical comparisons. -/
theorem extension_scaling (ι : Type u) :
    PointedMonoidAtlasExtension.map (scaling ι) ≫
        (affineComparison (.of (PointedMonoidAffineSpace.Coordinates ι))).hom =
      (productComparisonIso (space ι) (PointedMonoidAffineSpace.space ι)).hom ≫
        prod.map (affineComparison (.of (Characters ι))).hom
          (affineComparison (.of (PointedMonoidAffineSpace.Coordinates ι))).hom ≫ ordinaryScaling ι :=
  map_affineOperation (A := .of (Characters ι))
    (B := .of (PointedMonoidAffineSpace.Coordinates ι))
    (C := .of (PointedMonoidAffineSpace.Coordinates ι)) (coaction ι)

end PointedMonoidTorus

namespace PointedMonoidAtlasExtension

/-- The established terminal and binary-product comparisons preserve all finite products. -/
instance extensionPreservesFiniteProducts : PreservesFiniteProducts extensionFunctor.{u} := by
  haveI : HasFiniteProducts PointedMonoidScheme.Scheme.{u} :=
    hasFiniteProducts_of_has_binary_and_terminal
  haveI : PreservesLimitsOfShape (Discrete WalkingPair) extensionFunctor.{u} :=
    preservesBinaryProducts_of_isIso_prodComparison _
  haveI : PreservesLimitsOfShape (Discrete PEmpty) extensionFunctor.{u} :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal _

/-- The canonical monoidal structure is derived from geometric product preservation. -/
@[instance_reducible] def extensionMonoidal : extensionFunctor.{u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

end PointedMonoidAtlasExtension

namespace PointedMonoidTorus

/-- The extended torus is an ordinary scheme group object by native functorial transport. -/
@[instance_reducible] def extendedGroupObject (ι : Type u) :
    GrpObj (PointedMonoidAtlasExtension.extension (space ι)) := by
  letI := PointedMonoidAtlasExtension.extensionMonoidal
  exact PointedMonoidAtlasExtension.extensionFunctor.grpObjObj

end PointedMonoidTorus

namespace PointedMonoidTorus
open PointedMonoidScheme.Scheme

/-- Coordinate scaling fixes the origin on every intrinsic test scheme. -/
theorem scaling_origin {ι : Type u} {X : PointedMonoidScheme.Scheme.{u}}
    (t : X ⟶ space ι) :
    prod.lift t (toBase X ≫ PointedMonoidAffineSpace.origin ι) ≫ scaling ι =
      toBase X ≫ PointedMonoidAffineSpace.origin ι := by
  apply PointedMonoidAffineSpace.morphism_ext
  intro A q
  funext i
  simp only [← Category.assoc, affinePoints_scaling, PointedMonoidAffineSpace.affinePoints_origin]
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd]
  rw [← Category.assoc, PointedMonoidAffineSpace.affinePoints_origin, mul_zero]

end PointedMonoidTorus

namespace PointedMonoidTorus

/-- The native spectrum of the integral character algebra inherits the split torus group. -/
@[instance_reducible] def ordinaryGroupObject (ι : Type u) :
    GrpObj (AlgebraicGeometry.Spec (.of (AddMonoidAlgebra ℤ (ι →₀ ℤ)))) := by
  letI := extendedGroupObject ι
  exact GrpObj.ofIso (extensionIso ι)

end PointedMonoidTorus
