import Applications.Geometry.PointedMonoidProducts
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Coordinate affine spaces over pointed monoids

The coordinate monoid is free, with no restriction on images of generators.
Contracted integral monoid algebra recovers the ordinary polynomial ring.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open PointedMonoidAlgebra
universe u v
namespace PointedMonoidAffineSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The free pointed commutative monoid on the coordinate set. -/
abbrev Coordinates (ι : Type u) := WithZero (Multiplicative (ι →₀ ℕ))

/-- A coordinate generator. -/
def coordinate {ι : Type u} (i : ι) : Coordinates ι :=
  (Multiplicative.ofAdd (Finsupp.single i 1) : Multiplicative (ι →₀ ℕ))

/-- Arbitrary coordinate values, including zero, classify pointed monoid maps. -/
def homEquiv (ι : Type u) (M : Type v) [CommMonoidWithZero M] :
    (Coordinates ι →*₀ M) ≃ (ι → M) :=
  WithZero.lift'.symm.trans <|
    AddMonoidHom.toMultiplicativeLeft.symm.trans <|
      Finsupp.liftAddHom.toEquiv.symm.trans <|
        (Equiv.piCongrRight fun _ => (multiplesHom (Additive M)).symm).trans <|
          Equiv.piCongrRight fun _ => Additive.toMul

@[simp] theorem homEquiv_apply {ι : Type u} {M : Type v} [CommMonoidWithZero M]
    (f : Coordinates ι →*₀ M) (i : ι) : homEquiv ι M f i = f (coordinate i) := rfl

@[simp] theorem homEquiv_symm_coordinate {ι : Type u} {M : Type v}
    [CommMonoidWithZero M] (x : ι → M) (i : ι) :
    (homEquiv ι M).symm x (coordinate i) = x i :=
  congrFun ((homEquiv ι M).apply_symm_apply x) i

@[ext] theorem hom_ext {ι : Type u} {M : Type v} [CommMonoidWithZero M]
    {f g : Coordinates ι →*₀ M} (h : ∀ i, f (coordinate i) = g (coordinate i)) : f = g :=
  (homEquiv ι M).injective (funext h)

/-- The contracted coordinate ring is the native multivariate polynomial ring. -/
def polynomialEquiv (ι : Type u) : Extension (Coordinates ι) ≃+* MvPolynomial ι ℤ :=
  (withZeroEquiv (Multiplicative (ι →₀ ℕ))).trans
    (AddMonoidAlgebra.toMultiplicative ℤ (ι →₀ ℕ)).symm

@[simp] theorem polynomialEquiv_coordinate {ι : Type u} (i : ι) :
    polynomialEquiv ι (unit (Coordinates ι) (coordinate i)) = MvPolynomial.X i := by
  apply (AddMonoidAlgebra.toMultiplicative ℤ (ι →₀ ℕ)).injective
  simp [polynomialEquiv, coordinate, MvPolynomial.X, MvPolynomial.monomial,
    AddMonoidAlgebra.toMultiplicative_single, MonoidAlgebra.of]

/-- Intrinsic affine space, for any set of coordinates. Finite sets give finite dimension. -/
abbrev space (ι : Type u) : PointedMonoidScheme.Scheme.{u} :=
  PointedMonoidScheme.Scheme.affine (.of (Coordinates ι))

/-- Points of affine space on an affine test scheme are coordinate tuples. -/
def affinePoints (ι : Type u) (A : PointedCommMonCat.{u}) :
    (PointedMonoidScheme.Scheme.affine A ⟶ space ι) ≃ (ι → A) :=
  (PointedMonoidScheme.Scheme.affineHomEquiv (.of (Coordinates ι)) A).symm.trans
    (homEquiv ι A)

/-- Global ring extension recovers the ordinary integral affine space. -/
def extensionIso (ι : Type u) :
    PointedMonoidAtlasExtension.extension (space ι) ≅
      AlgebraicGeometry.Spec (.of (MvPolynomial ι ℤ)) :=
  PointedMonoidAtlasExtension.affineComparison (.of (Coordinates ι)) ≪≫
    AlgebraicGeometry.Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (polynomialEquiv ι)).symm.op

/-- The free affine coordinate monoid has only the identity as a unit. -/
theorem isUnit_iff_eq_one {ι : Type u} (x : Coordinates ι) : IsUnit x ↔ x = 1 := by
  constructor
  · rintro ⟨a, rfl⟩
    have h := a.val_inv
    change (a : Coordinates ι) * (↑(a⁻¹) : Coordinates ι) = 1 at h
    obtain ⟨f, hf⟩ := WithZero.ne_zero_iff_exists.mp (Units.ne_zero a)
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp (Units.ne_zero a⁻¹)
    rw [← hf, ← hg, ← WithZero.coe_mul, ← WithZero.coe_one] at h
    have hfg : f.toAdd + g.toAdd = 0 := congrArg Multiplicative.toAdd (WithZero.coe_injective h)
    have hf0 : f.toAdd = 0 := by
      ext i
      have hi := congrArg (fun k : ι →₀ ℕ => k i) hfg
      simpa using (Nat.add_eq_zero_iff.mp hi).1
    rw [← hf]
    exact congrArg (fun k : ι →₀ ℕ =>
      ((Multiplicative.ofAdd k : Multiplicative (ι →₀ ℕ)) : Coordinates ι)) hf0
  · rintro rfl
    exact isUnit_one

open PointedMonoidScheme.Scheme

@[simp] theorem affinePoints_map {ι : Type u} {A : PointedCommMonCat.{u}}
    (f : Coordinates ι →*₀ A) : affinePoints ι A (affineMap f) = homEquiv ι A f := by
  exact congrArg (homEquiv ι A) ((affineHomEquiv (.of (Coordinates ι)) A).symm_apply_apply f)

/-- Coordinate values determine maps to affine space on every intrinsic source. -/
theorem morphism_ext {ι : Type u} {X : PointedMonoidScheme.Scheme.{u}}
    {f g : X ⟶ space ι}
    (h : ∀ (A : PointedCommMonCat.{u}) (q : affine A ⟶ X),
      affinePoints ι A (q ≫ f) = affinePoints ι A (q ≫ g)) : f = g := by
  apply cover_hom_ext
    (fun i : PointedMonoidAtlasExtension.Chart X => affine i.monoid) X
    affineChart (affineChart_cover X)
  intro i
  exact (affinePoints ι i.monoid).injective (h _ _)

/-- Zero-dimensional affine space is terminal, including arbitrary intrinsic sources. -/
def zeroIsTerminal (ι : Type u) [IsEmpty ι] : IsTerminal (space ι) :=
  IsTerminal.ofUniqueHom
    (fun X => toBase X ≫ affineMap ((homEquiv ι fOne).symm isEmptyElim))
    (fun _ _ => morphism_ext (fun _ _ => funext fun i => isEmptyElim i))

/-- One coordinate recovers the existing named free pointed monoid. -/
def rankOneCoordinatesIso {ι : Type} [Subsingleton ι] (i : ι) :
    (.of (Coordinates ι) : PointedCommMonCat) ≅ .of Free where
  hom := (homEquiv ι Free).symm fun _ => generator
  inv := (freeHomEquiv (Coordinates ι)).symm (coordinate i)
  hom_inv_id := by
    apply hom_ext
    intro j
    change (freeHomEquiv (Coordinates ι)).symm (coordinate i)
      ((homEquiv ι Free).symm (fun _ => generator) (coordinate j)) = coordinate j
    rw [homEquiv_symm_coordinate, freeHomEquiv_symm_generator]
    exact congrArg coordinate (Subsingleton.elim i j)
  inv_hom_id := by
    apply (freeHomEquiv Free).injective
    change (homEquiv ι Free).symm (fun _ => generator)
      ((freeHomEquiv (Coordinates ι)).symm (coordinate i) generator) = generator
    rw [freeHomEquiv_symm_generator, homEquiv_symm_coordinate]

/-- The one-coordinate affine scheme is the existing affine line. -/
def rankOneIso {ι : Type} [Subsingleton ι] (i : ι) :
    space ι ≅ affine (.of Free) :=
  (spec.mapIso (rankOneCoordinatesIso i).op).symm

/-- Coordinate assignments extend by the ordinary multivariate polynomial evaluation. -/
theorem polynomial_eval {ι : Type u} {R : Type v} [CommRing R] (x : ι → R) :
    (MvPolynomial.eval₂Hom (Int.castRingHom R) x).comp (polynomialEquiv ι).toRingHom =
      PointedMonoidAlgebra.lift ((homEquiv ι R).symm x) := by
  apply PointedMonoidAlgebra.homEquiv.injective
  apply hom_ext
  intro i
  change MvPolynomial.eval₂Hom (Int.castRingHom R) x
    (polynomialEquiv ι (unit (Coordinates ι) (coordinate i))) =
    PointedMonoidAlgebra.lift ((homEquiv ι R).symm x) (unit (Coordinates ι) (coordinate i))
  rw [polynomialEquiv_coordinate, MvPolynomial.eval₂Hom_X', lift_unit, homEquiv_symm_coordinate]

/-- Affine coordinate values are natural under arbitrary affine test maps. -/
theorem affinePoints_comp {ι : Type u} {A B : PointedCommMonCat.{u}}
    (f : affine A ⟶ affine B) (g : affine B ⟶ space ι) (i : ι) :
    affinePoints ι A (f ≫ g) i =
      ((affineHomEquiv B A).symm f) (affinePoints ι B g i) := by
  obtain ⟨f, rfl⟩ := (affineHomEquiv B A).surjective f
  obtain ⟨g, rfl⟩ := (affineHomEquiv (.of (Coordinates ι)) B).surjective g
  change affinePoints ι A (affineMap f ≫ affineMap g) i = _
  rw [← affineMap_comp, affinePoints_map]
  simp only [Equiv.symm_apply_apply, affinePoints, Equiv.trans_apply]
  rfl

/-- The coordinate origin is a genuine base-valued point. -/
def origin (ι : Type u) : baseScheme ⟶ space ι :=
  affineMap ((homEquiv ι fOne).symm fun _ => 0)

@[simp] theorem affinePoints_origin {ι : Type u} {A : PointedCommMonCat.{u}}
    (q : affine A ⟶ baseScheme) (i : ι) :
    affinePoints ι A (q ≫ origin ι) i = 0 := by
  rw [origin, affinePoints_comp, affinePoints_map, Equiv.apply_symm_apply, map_zero]

end PointedMonoidAffineSpace
