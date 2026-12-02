import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Data.Finsupp.Multiset
/-! # Free pointed commutative semirings

The native semiring congruence kills precisely the basis element at monoid zero.
An independently proved erased-coefficient normal form supplies injectivity and
a multiset view. The universal extension works for arbitrary commutative
semirings, including zero divisors, trivial carriers and maps killing generators.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical
namespace PointedMonoidSemiring
variable {B : Type*} [CommMonoidWithZero B]
open MonoidAlgebra

/-- Erase the coefficient at the absorbing monoid zero. -/
def normal (x : MonoidAlgebra ℕ B) : MonoidAlgebra ℕ B := x.erase 0
@[simp] theorem normal_zero : normal (0 : MonoidAlgebra ℕ B) = 0 := by simp [normal]
@[simp] theorem normal_add (x y : MonoidAlgebra ℕ B) : normal (x+y) = normal x + normal y := by
  ext b
  simp [normal, Finsupp.erase_add]
@[simp] theorem normal_single_zero (n : ℕ) : normal (single (0 : B) n) = 0 := by simp [normal]
@[simp] theorem normal_single_zero_mul (n : ℕ) (x : MonoidAlgebra ℕ B) :
    normal (single 0 n * x) = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [mul_add, hx, hy]
  | single b c => simp
@[simp] theorem normal_mul_single_zero (x : MonoidAlgebra ℕ B) (n : ℕ) :
    normal (x * single 0 n) = 0 := by rw [mul_comm]; exact normal_single_zero_mul n x

theorem normal_mul (x y : MonoidAlgebra ℕ B) : normal (x*y) = normal (normal x * normal y) := by
  conv_lhs => rw [← x.erase_add_single 0, ← y.erase_add_single 0]
  simp only [add_mul, mul_add, normal_add, normal_mul_single_zero, normal_single_zero_mul,
    add_zero]
  rfl

/-- Equality of erased normal forms is a semiring congruence. -/
def normalCon (B : Type*) [CommMonoidWithZero B] : RingCon (MonoidAlgebra ℕ B) where
  r x y := normal x = normal y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  add' hx hy := by simp only [normal_add, hx, hy]
  mul' {x y z w} hx hy := by rw [normal_mul x z, normal_mul y w, hx, hy]

/-- Only the zero basis generator is contracted. -/
def zeroCon (B : Type*) [CommMonoidWithZero B] : RingCon (MonoidAlgebra ℕ B) :=
  ringConGen (fun x y => x = single 0 1 ∧ y = 0)

theorem zeroCon_le_normalCon : zeroCon B ≤ normalCon B := by
  apply RingCon.ringConGen_le.mpr
  rintro x y ⟨rfl,rfl⟩
  change normal (single (0 : B) 1) = normal 0
  simp
end PointedMonoidSemiring

namespace PointedMonoidSemiring
open MonoidAlgebra
variable (B : Type*) [CommMonoidWithZero B]
/-- The free commutative semiring on a pointed commutative monoid. -/
abbrev Free := (zeroCon B).Quotient
/-- The quotient map from the uncontracted natural monoid algebra. -/
def mk : MonoidAlgebra ℕ B →+* Free B := (zeroCon B).mk'
@[simp] theorem mk_single_zero (n : ℕ) : mk B (single 0 n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [single_add, map_add, ih, zero_add]
    exact (zeroCon B).eq.mpr (RingCon.le_ringConGen _ _ ⟨rfl,rfl⟩)

theorem mk_normal (x : MonoidAlgebra ℕ B) : mk B (normal x) = mk B x := by
  have h := congrArg (mk B) (x.erase_add_single 0)
  change mk B (x.erase 0) = mk B x
  simpa only [map_add, mk_single_zero, add_zero] using h

theorem mk_eq_iff (x y : MonoidAlgebra ℕ B) : mk B x = mk B y ↔ normal x = normal y := by
  constructor
  · intro h
    exact zeroCon_le_normalCon ((zeroCon B).eq.mp h)
  · intro h
    rw [← mk_normal B x, ← mk_normal B y, h]

/-- The injective pointed multiplicative generator map. -/
def generator : B →*₀ Free B where
  toMonoidHom := (mk B).toMonoidHom.comp (MonoidAlgebra.of ℕ B)
  map_zero' := mk_single_zero B 1

theorem generator_injective : Function.Injective (generator B) := by
  classical
  intro x y h
  change mk B (single x 1) = mk B (single y 1) at h
  have hn := (mk_eq_iff B _ _).mp h
  by_contra hxy
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := Ne.symm hxy
    have he := congrArg (fun a : MonoidAlgebra ℕ B => a.coeff y) hn
    simp [normal, hy] at he
  · have he := congrArg (fun a : MonoidAlgebra ℕ B => a.coeff x) hn
    simp [normal, hx, hxy] at he
end PointedMonoidSemiring

namespace PointedMonoidSemiring
open MonoidAlgebra
variable {B : Type*} [CommMonoidWithZero B] {S : Type*} [CommSemiring S]

/-- Uniquely extend a pointed monoid map into any commutative semiring. -/
def lift (f : B →*₀ S) : Free B →+* S :=
  (zeroCon B).lift (MonoidAlgebra.lift ℕ S B f.toMonoidHom).toRingHom (by
    apply RingCon.ringConGen_le.mpr
    rintro x y ⟨rfl,rfl⟩
    change MonoidAlgebra.lift ℕ S B f.toMonoidHom (single 0 1) =
      MonoidAlgebra.lift ℕ S B f.toMonoidHom 0
    simp)

@[simp] theorem lift_generator (f : B →*₀ S) (b : B) : lift f (generator B b) = f b := by
  change MonoidAlgebra.lift ℕ S B f.toMonoidHom (single b 1) = f b
  simp

@[ext] theorem hom_ext {f g : Free B →+* S}
    (h : ∀ b, f (generator B b) = g (generator B b)) : f = g := by
  apply RingCon.Quotient.hom_ext
  apply MonoidAlgebra.ringHom_ext'
  · exact Subsingleton.elim _ _
  · ext b
    exact h b

/-- The free pointed-semiring universal property with both inverse laws. -/
def homEquiv : (Free B →+* S) ≃ (B →*₀ S) where
  toFun f := f.toMonoidWithZeroHom.comp (generator B)
  invFun := lift
  left_inv f := by apply hom_ext; intro b; exact lift_generator _ _
  right_inv f := by ext b; exact lift_generator _ _
end PointedMonoidSemiring

namespace PointedMonoidSemiring
open MonoidAlgebra
variable (B : Type*) [CommMonoidWithZero B]

theorem sum_coeffMultiset (x : MonoidAlgebra ℕ B) :
    (x.coeff.toMultiset.map (generator B)).sum = mk B x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [Finsupp.toMultiset_add, hx, hy]
  | single b n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [single_add, map_add, ← ih]
      simp [Finsupp.toMultiset_add, Multiset.map_add, generator, mk]

/-- The canonical multiset of nonzero coefficients, retaining multiplicities. -/
def normalForm : Free B → Multiset B :=
  Quotient.lift (fun x : MonoidAlgebra ℕ B => (normal x).coeff.toMultiset)
    (fun _ _ h => congrArg (fun x : MonoidAlgebra ℕ B => x.coeff.toMultiset)
      (zeroCon_le_normalCon h))

@[simp] theorem normalForm_mk (x : MonoidAlgebra ℕ B) :
    normalForm B (mk B x) = (normal x).coeff.toMultiset := rfl

@[simp] theorem normalForm_zero : normalForm B 0 = 0 := by
  change (normal (0 : MonoidAlgebra ℕ B)).coeff.toMultiset = 0
  simp

@[simp] theorem normalForm_add (x y : Free B) :
    normalForm B (x+y) = normalForm B x + normalForm B y := by
  obtain ⟨a,rfl⟩ := (zeroCon B).mk'_surjective x
  obtain ⟨b,rfl⟩ := (zeroCon B).mk'_surjective y
  change (normal (a+b)).coeff.toMultiset = (normal a).coeff.toMultiset + (normal b).coeff.toMultiset
  simp [Finsupp.toMultiset_add]

theorem sum_normalForm (x : Free B) : ( (normalForm B x).map (generator B)).sum = x := by
  obtain ⟨a,rfl⟩ := (zeroCon B).mk'_surjective x
  exact (sum_coeffMultiset B (normal a)).trans (mk_normal B a)

theorem normalForm_injective : Function.Injective (normalForm B) := by
  intro x y h
  rw [← sum_normalForm B x, ← sum_normalForm B y, h]
end PointedMonoidSemiring

namespace PointedMonoidSemiring
open MonoidAlgebra
variable (B : Type*) [CommMonoidWithZero B]

@[simp] theorem normalForm_generator (b : B) :
    normalForm B (generator B b) = if b = 0 then 0 else {b} := by
  classical
  change (normal (single b 1)).coeff.toMultiset = _
  by_cases hb : b = 0
  · subst b; simp
  · simp [normal, Finsupp.erase_single_ne (Ne.symm hb), hb]

/-- Interpret a finite raw formal sum, ignoring its zero terms. -/
def ofMultiset (s : Multiset B) : Free B := (s.map (generator B)).sum

@[simp] theorem ofMultiset_zero : ofMultiset B 0 = 0 := rfl
@[simp] theorem ofMultiset_cons (b : B) (s : Multiset B) :
    ofMultiset B (b ::ₘ s) = generator B b + ofMultiset B s := by simp [ofMultiset]
@[simp] theorem ofMultiset_add (s t : Multiset B) :
    ofMultiset B (s+t) = ofMultiset B s + ofMultiset B t := by simp [ofMultiset]

theorem normalForm_ofMultiset (s : Multiset B) :
    normalForm B (ofMultiset B s) = s.filter (· ≠ 0) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    by_cases hb : b = 0
    · subst b; simp [ih]
    · simp [ih, hb]

@[simp] theorem ofMultiset_normalForm (x : Free B) : ofMultiset B (normalForm B x) = x :=
  sum_normalForm B x

theorem exists_multiset (x : Free B) : ∃ s, ofMultiset B s = x :=
  ⟨normalForm B x, ofMultiset_normalForm B x⟩

theorem zero_not_mem_normalForm (x : Free B) : (0 : B) ∉ normalForm B x := by
  classical
  have h := normalForm_ofMultiset B (normalForm B x)
  rw [ofMultiset_normalForm] at h
  rw [h]
  simp

theorem ofMultiset_eq_iff (s t : Multiset B) :
    ofMultiset B s = ofMultiset B t ↔ s.filter (· ≠ 0) = t.filter (· ≠ 0) := by
  classical
  rw [← (normalForm_injective B).eq_iff, normalForm_ofMultiset, normalForm_ofMultiset]
end PointedMonoidSemiring

namespace PointedMonoidSemiring
variable {B C D : Type*} [CommMonoidWithZero B] [CommMonoidWithZero C] [CommMonoidWithZero D]
variable {S T : Type*} [CommSemiring S] [CommSemiring T]

/-- Functorial action on formal sums, including maps killing nonzero coefficients. -/
def map (f : B →*₀ C) : Free B →+* Free C :=
  lift (S := Free C) ((generator C).comp f)

@[simp] theorem map_generator (f : B →*₀ C) (b : B) :
    map f (generator B b) = generator C (f b) := lift_generator (S := Free C) _ _

@[simp] theorem map_id : map (MonoidWithZeroHom.id B) = RingHom.id (Free B) := by
  apply hom_ext (S := Free B)
  intro b
  simp

@[simp] theorem map_comp (g : C →*₀ D) (f : B →*₀ C) :
    map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext (S := Free D)
  intro b
  simp

theorem lift_comp (f : B →*₀ C) (g : C →*₀ S) :
    lift (g.comp f) = (lift g).comp (map f) := by
  apply hom_ext
  intro b
  simp

theorem comp_lift (f : B →*₀ S) (g : S →+* T) :
    g.comp (lift f) = lift (g.toMonoidWithZeroHom.comp f) := by
  apply hom_ext
  intro b
  simp

@[simp] theorem lift_ofMultiset (f : B →*₀ S) (s : Multiset B) :
    lift f (ofMultiset B s) = (s.map f).sum := by
  simp only [ofMultiset, map_multiset_sum, Multiset.map_map, Function.comp_def, lift_generator]

@[simp] theorem map_ofMultiset (f : B →*₀ C) (s : Multiset B) :
    map f (ofMultiset B s) = ofMultiset C (s.map f) := by
  simp only [ofMultiset, map_multiset_sum, Multiset.map_map, Function.comp_def, map_generator]

theorem ofMultiset_mul (s t : Multiset B) :
    ofMultiset B s * ofMultiset B t =
      ofMultiset B (s.bind fun b => t.map (b * ·)) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    simp only [ofMultiset_cons, add_mul, ih, Multiset.cons_bind, ofMultiset_add]
    congr 1
    simp only [ofMultiset, Multiset.map_map, Function.comp_def, map_mul,
      ← Multiset.sum_map_mul_left]
end PointedMonoidSemiring

namespace PointedMonoidSemiring
variable {B C : Type*} [CommMonoidWithZero B] [CommMonoidWithZero C]

/-- Mapping a normalized sum erases every generator killed by the pointed map. -/
theorem normalForm_map (f : B →*₀ C) (x : Free B) :
    normalForm C (map f x) = ((normalForm B x).map f).filter (· ≠ 0) := by
  rw [← ofMultiset_normalForm B x, map_ofMultiset, normalForm_ofMultiset]
  rw [ofMultiset_normalForm]
end PointedMonoidSemiring
