import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! # Integral extension of pointed commutative monoids

The basis vector at zero is killed before applying the universal property.
Neither the source monoid nor the target ring is required to be nontrivial.
-/

noncomputable section

universe u v w

namespace PointedMonoidAlgebra

open CategoryTheory

/-- Commutative monoids with absorbing zero, including the one-element monoid. -/
structure PointedCommMonCat where
  of ::
  carrier : Type u
  [str : CommMonoidWithZero carrier]

attribute [instance] PointedCommMonCat.str

instance : CoeSort PointedCommMonCat.{u} (Type u) := ⟨PointedCommMonCat.carrier⟩

instance : LargeCategory PointedCommMonCat.{u} where
  Hom X Y := X →*₀ Y
  id X := MonoidWithZeroHom.id X
  comp f g := g.comp f

variable (M : Type u) [CommMonoidWithZero M]

/-- The ideal forcing the basis vector at monoid zero to vanish. -/
def zeroIdeal : Ideal (MonoidAlgebra ℤ M) :=
  Ideal.span {MonoidAlgebra.single (0 : M) (1 : ℤ)}

/-- The contracted integral monoid algebra. -/
abbrev Extension := MonoidAlgebra ℤ M ⧸ zeroIdeal M

/-- The universal multiplicative pointed map into the extension. -/
def unit : M →*₀ Extension M where
  toMonoidHom := (Ideal.Quotient.mk (zeroIdeal M)).toMonoidHom.comp (MonoidAlgebra.of ℤ M)
  map_zero' := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

variable {M} {R : Type v} [CommRing R]

/-- Extension of a pointed monoid map by integer linearity. -/
def lift (f : M →*₀ R) : Extension M →+* R :=
  Ideal.Quotient.lift (zeroIdeal M) (MonoidAlgebra.lift ℤ R M f.toMonoidHom).toRingHom
    (by
      intro x hx
      have h : zeroIdeal M ≤ RingHom.ker
          (MonoidAlgebra.lift ℤ R M f.toMonoidHom).toRingHom := by
        apply Ideal.span_le.mpr
        intro y hy
        rcases Set.mem_singleton_iff.mp hy with rfl
        simp
      exact h hx)

@[simp] theorem lift_unit (f : M →*₀ R) (m : M) : lift f (unit M m) = f m := by
  change MonoidAlgebra.lift ℤ R M f.toMonoidHom (MonoidAlgebra.single m 1) = f m
  simp

/-- Ring maps from the extension are determined by their values on the monoid. -/
@[ext] theorem hom_ext {f g : Extension M →+* R}
    (h : ∀ m, f (unit M m) = g (unit M m)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MonoidAlgebra.ringHom_ext'
  · exact Subsingleton.elim _ _
  · ext m
    exact h m

/-- The actual hom-set equivalence, with no supplied universal-property assumption. -/
def homEquiv : (Extension M →+* R) ≃ (M →*₀ R) where
  toFun f := f.toMonoidWithZeroHom.comp (unit M)
  invFun := lift
  left_inv f := by apply hom_ext; intro m; simp
  right_inv f := by ext m; simp

/-- The ring map induced by a pointed monoid map. -/
def map {N : Type v} [CommMonoidWithZero N] (f : M →*₀ N) :
    Extension M →+* Extension N := lift ((unit N).comp f)

@[simp] theorem map_unit {N : Type v} [CommMonoidWithZero N] (f : M →*₀ N) (m : M) :
    map f (unit M m) = unit N (f m) := lift_unit _ _

@[simp] theorem map_id : map (MonoidWithZeroHom.id M) = RingHom.id (Extension M) := by
  apply hom_ext
  intro m
  simp

@[simp] theorem map_comp {N : Type v} {P : Type w}
    [CommMonoidWithZero N] [CommMonoidWithZero P] (f : M →*₀ N) (g : N →*₀ P) :
    map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext
  intro m
  simp

/-- Naturality in the pointed monoid. -/
theorem lift_comp {N : Type w} [CommMonoidWithZero N] (f : M →*₀ N) (g : N →*₀ R) :
    lift (g.comp f) = (lift g).comp (map f) := by
  apply hom_ext
  intro m
  simp

/-- Naturality in the commutative ring. -/
theorem comp_lift {S : Type w} [CommRing S] (f : M →*₀ R) (g : R →+* S) :
    g.comp (lift f) = lift (g.toMonoidWithZeroHom.comp f) := by
  apply hom_ext
  intro m
  simp

/-- The uncontracted algebra retains a nonzero vector indexed by monoid zero. -/
theorem uncontracted_zero_ne_zero :
    MonoidAlgebra.single (0 : M) (1 : ℤ) ≠ 0 := by
  simp

/-- Forget addition and additive inverses, retaining multiplication, zero and one. -/
def forgetToPointed : CommRingCat.{u} ⥤ PointedCommMonCat.{u} where
  obj R := .of R
  map f := f.hom.toMonoidWithZeroHom

/-- Freely add integer linear combinations, respecting the absorbing zero. -/
def extensionFunctor : PointedCommMonCat.{u} ⥤ CommRingCat.{u} where
  obj M := .of (Extension M)
  map f := CommRingCat.ofHom (map f)
  map_id M := by apply CommRingCat.hom_ext; exact map_id
  map_comp f g := by apply CommRingCat.hom_ext; exact map_comp f g

/-- The contracted integral monoid algebra is left adjoint to multiplicative forgetting. -/
def adjunction : extensionFunctor.{u} ⊣ forgetToPointed.{u} :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun M R => by
      change ((CommRingCat.of (Extension M)) ⟶ R) ≃ (M →*₀ R)
      exact
      { toFun := fun f => homEquiv f.hom
        invFun := fun f => CommRingCat.ofHom (lift f)
        left_inv := fun f => by
          apply CommRingCat.hom_ext
          exact homEquiv.left_inv f.hom
        right_inv := homEquiv.right_inv }
    homEquiv_naturality_left_symm := fun {M N R} f g => by
      apply CommRingCat.hom_ext
      exact lift_comp (R := R) f g
    homEquiv_naturality_right := fun f g => by rfl }

/-- Evaluation of the extension of a ring back in that ring. -/
def counit (R : Type v) [CommRing R] : Extension R →+* R :=
  lift (MonoidWithZeroHom.id R)

@[simp] theorem counit_unit (R : Type v) [CommRing R] (r : R) :
    counit R (unit R r) = r := lift_unit _ _

/-- The triangle identity at a pointed monoid. -/
theorem left_triangle :
    (counit (Extension M)).comp (map (unit M)) = RingHom.id (Extension M) := by
  apply hom_ext
  intro m
  simp

/-- The triangle identity at a ring. -/
theorem right_triangle (R : Type v) [CommRing R] :
    (counit R).toMonoidWithZeroHom.comp (unit R) = MonoidWithZeroHom.id R := by
  ext r
  simp

section WithZero

variable (A : Type u) [CommMonoid A]

/-- Removing the adjoined zero identifies the contracted algebra with the ordinary algebra. -/
def withZeroEquiv : Extension (WithZero A) ≃+* MonoidAlgebra ℤ A :=
  RingEquiv.ofRingHom
    (lift (WithZero.lift' (MonoidAlgebra.of ℤ A)))
    (MonoidAlgebra.lift ℤ (Extension (WithZero A)) A
      ((unit (WithZero A)).toMonoidHom.comp WithZero.coeMonoidHom)).toRingHom
    (by
      apply MonoidAlgebra.ringHom_ext'
      · exact Subsingleton.elim _ _
      · ext a
        simp [MonoidAlgebra.of_apply])
    (by
      apply hom_ext
      intro a
      induction a using WithZero.recZeroCoe with
      | zero => simp
      | coe a => simp [MonoidAlgebra.of_apply])

@[simp] theorem withZeroEquiv_unit_coe (a : A) :
    withZeroEquiv A (unit (WithZero A) (a : WithZero A)) = MonoidAlgebra.of ℤ A a := by
  exact lift_unit _ _

/-- Recovery commutes with every ordinary monoid map. -/
theorem withZeroEquiv_natural {B : Type v} [CommMonoid B] (f : A →* B) :
    (withZeroEquiv B).toRingHom.comp (map (WithZero.map' f)) =
      (MonoidAlgebra.mapDomainRingHom ℤ f).comp (withZeroEquiv A).toRingHom := by
  apply hom_ext
  intro a
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a => simp [WithZero.map', MonoidAlgebra.of_apply]

end WithZero

/-- The pointed monoid with exactly zero and one. -/
abbrev Initial := WithZero PUnit.{u + 1}

/-- Its unique pointed map into any pointed commutative monoid. -/
def initialMap (M : Type u) [CommMonoidWithZero M] : Initial →*₀ M :=
  WithZero.lift' 1

theorem initialMap_unique (f : Initial →*₀ M) : f = initialMap M := by
  apply WithZero.monoidWithZeroHom_ext
  ext x
  have hx : x = (1 : PUnit) := Subsingleton.elim _ _
  subst x
  change f 1 = 1
  exact map_one f

/-- The categorical initial-object property in every universe. -/
def initialIsInitial : Limits.IsInitial (PointedCommMonCat.of Initial.{u}) :=
  Limits.IsInitial.ofUniqueHom (fun M => initialMap M) (fun _ f => initialMap_unique f)

/-- Extension of the initial pointed monoid is the integer ring. -/
def initialEquiv : Extension Initial.{u} ≃+* ℤ :=
  (withZeroEquiv PUnit.{u + 1}).trans (MonoidAlgebra.uniqueRingEquiv PUnit.{u + 1})

@[simp] theorem initialEquiv_one : initialEquiv (unit Initial 1) = 1 := by simp

/-- The trivial pointed monoid is allowed, and its extension is the zero ring. -/
instance extensionSubsingleton [Subsingleton M] : Subsingleton (Extension M) := by
  apply subsingleton_of_zero_eq_one
  calc
    (0 : Extension M) = unit M 0 := (map_zero (unit M)).symm
    _ = unit M 1 := congrArg (unit M) (Subsingleton.elim _ _)
    _ = 1 := map_one (unit M)

/-- Explicit comparison with Mathlib's one-element ring. -/
def trivialEquiv : Extension PUnit ≃+* PUnit where
  toFun _ := PUnit.unit
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The free pointed commutative monoid on one generator. -/
abbrev Free := WithZero (Multiplicative ℕ)

/-- The pointed free abelian group on one generator. -/
abbrev Laurent := WithZero (Multiplicative ℤ)

/-- Maps out of the free pointed monoid are exactly choices of one element. -/
def freeHomEquiv (M : Type u) [CommMonoidWithZero M] : (Free →*₀ M) ≃ M :=
  WithZero.lift'.symm.trans (powersHom M).symm

/-- Maps from the pointed free group are exactly choices of a unit. -/
def laurentHomEquiv (M : Type u) [CommMonoidWithZero M] : (Laurent →*₀ M) ≃ Mˣ :=
  WithZero.lift'.symm.trans
    (MonoidHom.toHomUnitsMulEquiv.toEquiv.trans (zpowersHom Mˣ).symm)

/-- The polynomial recovery, using Mathlib's ordinary polynomial type. -/
def polynomialEquiv : Extension Free ≃+* Polynomial ℤ :=
  (withZeroEquiv (Multiplicative ℕ)).trans
    ((AddMonoidAlgebra.toMultiplicative ℤ ℕ).symm.trans (Polynomial.toFinsuppIso ℤ).symm)

/-- The Laurent polynomial recovery, using Mathlib's Laurent polynomial type. -/
def laurentEquiv : Extension Laurent ≃+* LaurentPolynomial ℤ :=
  (withZeroEquiv (Multiplicative ℤ)).trans (AddMonoidAlgebra.toMultiplicative ℤ ℤ).symm

/-- The chosen polynomial generator. -/
def generator : Free := (Multiplicative.ofAdd 1 : Multiplicative ℕ)

/-- The chosen invertible Laurent generator. -/
def laurentGenerator : Laurent := (Multiplicative.ofAdd 1 : Multiplicative ℤ)

@[simp] theorem freeHomEquiv_apply (f : Free →*₀ M) : freeHomEquiv M f = f generator := rfl

@[simp] theorem laurentHomEquiv_apply (f : Laurent →*₀ M) :
    (laurentHomEquiv M f : M) = f laurentGenerator := rfl

@[simp] theorem polynomialEquiv_generator :
    polynomialEquiv (unit Free generator) = Polynomial.X := by
  change (Polynomial.toFinsuppIso ℤ).symm
    ((AddMonoidAlgebra.toMultiplicative ℤ ℕ).symm
      (withZeroEquiv (Multiplicative ℕ) (unit Free generator))) = _
  unfold generator
  rw [withZeroEquiv_unit_coe]
  apply (Polynomial.toFinsuppIso ℤ).injective
  apply (AddMonoidAlgebra.toMultiplicative ℤ ℕ).injective
  simp [MonoidAlgebra.of_apply, Polynomial.toFinsuppIso, Polynomial.toFinsupp_X]

@[simp] theorem laurentEquiv_generator :
    laurentEquiv (unit Laurent laurentGenerator) = LaurentPolynomial.T 1 := by
  change (AddMonoidAlgebra.toMultiplicative ℤ ℤ).symm
    (withZeroEquiv (Multiplicative ℤ) (unit Laurent laurentGenerator)) = _
  unfold laurentGenerator
  rw [withZeroEquiv_unit_coe]
  apply (AddMonoidAlgebra.toMultiplicative ℤ ℤ).injective
  simp only [RingEquiv.apply_symm_apply, MonoidAlgebra.of_apply,
    LaurentPolynomial.T, AddMonoidAlgebra.toMultiplicative_single]

/-- The free ring universal property is obtained through the contracted algebra. -/
def freeRingHomEquiv (R : Type v) [CommRing R] : (Extension Free →+* R) ≃ R :=
  homEquiv.trans (freeHomEquiv R)

/-- The Laurent ring universal property is obtained through the contracted algebra. -/
def laurentRingHomEquiv (R : Type v) [CommRing R] : (Extension Laurent →+* R) ≃ Rˣ :=
  homEquiv.trans (laurentHomEquiv R)

@[simp] theorem freeRingHomEquiv_apply (f : Extension Free →+* R) :
    freeRingHomEquiv R f = f (unit Free generator) := rfl

@[simp] theorem laurentRingHomEquiv_apply (f : Extension Laurent →+* R) :
    (laurentRingHomEquiv R f : R) = f (unit Laurent laurentGenerator) := rfl

/-- Equality of ring maps from the free extension can be checked at the generator. -/
theorem free_hom_ext {f g : Extension Free →+* R}
    (h : f (unit Free generator) = g (unit Free generator)) : f = g :=
  (freeRingHomEquiv R).injective h

/-- Equality of ring maps from the Laurent extension can be checked at its generator. -/
theorem laurent_hom_ext {f g : Extension Laurent →+* R}
    (h : f (unit Laurent laurentGenerator) = g (unit Laurent laurentGenerator)) : f = g :=
  (laurentRingHomEquiv R).injective (Units.ext h)

/-- Polynomial evaluation agrees with the public free-extension universal property. -/
theorem polynomial_eval_comparison (x : R) :
    (Polynomial.eval₂RingHom (Int.castRingHom R) x).comp polynomialEquiv.toRingHom =
      (freeRingHomEquiv R).symm x := by
  apply free_hom_ext
  change _ = freeRingHomEquiv R ((freeRingHomEquiv R).symm x)
  simp

/-- Laurent evaluation agrees with the public extension universal property at a chosen unit. -/
theorem laurent_eval_comparison (x : Rˣ) :
    (LaurentPolynomial.eval₂ (Int.castRingHom R) x).comp laurentEquiv.toRingHom =
      (laurentRingHomEquiv R).symm x := by
  apply laurent_hom_ext
  change _ = (laurentRingHomEquiv R ((laurentRingHomEquiv R).symm x) : R)
  rw [Equiv.apply_symm_apply]
  simp [LaurentPolynomial.eval₂_T]

/-- The initial recovery identifies the unique extension map with integer casting. -/
theorem initial_lift_comparison (R : Type v) [CommRing R] :
    (Int.castRingHom R).comp initialEquiv.{u}.toRingHom = lift (initialMap R) := by
  apply hom_ext
  intro x
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    have ha : a = (1 : PUnit) := Subsingleton.elim _ _
    subst a
    change (Int.castRingHom R) (initialEquiv (unit Initial 1)) = lift (initialMap R) 1
    simp

@[simp] theorem freeHomEquiv_symm_generator (x : M) :
    (freeHomEquiv M).symm x generator = x :=
  (freeHomEquiv M).apply_symm_apply x

@[simp] theorem laurentHomEquiv_symm_generator (x : Mˣ) :
    (laurentHomEquiv M).symm x laurentGenerator = (x : M) :=
  congrArg Units.val ((laurentHomEquiv M).apply_symm_apply x)

/-- The categorical unit is the public basis-class map. -/
theorem adjunction_unit_app (M : PointedCommMonCat.{u}) :
    adjunction.unit.app M = unit M := by
  apply MonoidWithZeroHom.ext
  intro m
  rfl

/-- The categorical counit is the public evaluation map. -/
theorem adjunction_counit_app (R : CommRingCat.{u}) :
    (adjunction.counit.app R).hom = counit R := rfl

/-- The second triangle is the actual adjunction triangle in the bundled category. -/
theorem adjunction_right_triangle (R : CommRingCat.{u}) :
    adjunction.unit.app (forgetToPointed.obj R) ≫
      forgetToPointed.map (adjunction.counit.app R) = 𝟙 _ :=
  adjunction.right_triangle_components R

/-- The first triangle is the actual adjunction triangle in the bundled category. -/
theorem adjunction_left_triangle (M : PointedCommMonCat.{u}) :
    extensionFunctor.map (adjunction.unit.app M) ≫
      adjunction.counit.app (extensionFunctor.obj M) = 𝟙 _ :=
  adjunction.left_triangle_components M

end PointedMonoidAlgebra
