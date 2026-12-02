import Applications.Geometry.PointedMonoidSemiring
import Applications.Matroid.Coefficients
import Mathlib.Tactic
import Mathlib.Algebra.GroupWithZero.TransferInstance
/-! # Positive ordered blueprints and null extraction

The positive band embedding keeps free pointed formal sums and the order
obtained by adding null increments. General extraction needs unique weak
inverses as a separate capability. The Hom comparison proves the adjunction
and full faithfulness on the band image; arbitrary ambient data is not recovered.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Classical
namespace Applications.Matroid.Coefficients
section ZeroErasure
variable {B : Type*} [Zero B] [NullRelation B] [NullLaws B]
theorem null_filter_add (s t : Multiset B) :
    IsNull (s.filter (· ≠ 0) + t) ↔ IsNull (s+t) := by
  induction s using Multiset.induction_on generalizing t with
  | empty => simp
  | @cons a s ih =>
    by_cases h : a = 0
    · subst a; simpa using ih t
    · simpa [h, Multiset.cons_add, Multiset.add_cons] using ih (a ::ₘ t)
theorem null_filter (s : Multiset B) : IsNull (s.filter (· ≠ 0)) ↔ IsNull s := by
  simpa using null_filter_add s 0
end ZeroErasure
end Applications.Matroid.Coefficients

namespace PositiveBlueprint
open Applications.Matroid.Coefficients PointedMonoidSemiring
variable {B : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]

/-- Nullity of a canonical free formal sum. -/
def Null (x : Free B) : Prop := IsNull (normalForm B x)
@[simp] theorem null_zero : Null (0 : Free B) := by simp [Null]
theorem null_add {x y : Free B} (hx : Null x) (hy : Null y) : Null (x+y) := by
  change IsNull (normalForm B (x+y))
  rw [normalForm_add]
  exact Band.add hx hy
@[simp] theorem null_ofMultiset (s : Multiset B) : Null (ofMultiset B s) ↔ IsNull s := by
  simp only [Null, normalForm_ofMultiset, null_filter]

theorem null_mul (x : Free B) {y : Free B} (hy : Null y) : Null (x*y) := by
  obtain ⟨s,rfl⟩ := exists_multiset B x
  obtain ⟨t,rfl⟩ := exists_multiset B y
  rw [null_ofMultiset] at hy
  rw [ofMultiset_mul, null_ofMultiset]
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons b s ih =>
    rw [Multiset.cons_bind]
    exact Band.add (Band.scale b hy) ih

/-- Positive order is addition of a null increment. -/
def LE (x y : Free B) : Prop := ∃ n, Null n ∧ y = x+n

@[instance_reducible] def partialOrder : PartialOrder (Free B) where
  le := LE
  le_refl x := ⟨0,null_zero,by simp⟩
  le_trans x y z := by
    rintro ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    exact ⟨n+m,null_add hn hm,add_assoc x n m⟩
  le_antisymm x y := by
    rintro ⟨n,hn,rfl⟩ ⟨m,hm,h⟩
    have hc := congrArg (fun a => (normalForm B a).card) h
    simp only [normalForm_add, Multiset.card_add] at hc
    have hn0 : normalForm B n = 0 := Multiset.card_eq_zero.mp (by omega)
    have hn' : n = 0 := (normalForm_injective B) (hn0.trans (normalForm_zero B).symm)
    simp [hn']

omit [Band B] in
theorem zero_le_iff (x : Free B) : LE 0 x ↔ Null x := by
  constructor
  · rintro ⟨n,hn,rfl⟩; simpa only [zero_add] using hn
  · intro hx; exact ⟨x,hx,(zero_add x).symm⟩
end PositiveBlueprint

universe u v w z u₁ v₁ u₂ v₂
/-- A generating pointed monoid in a partially ordered ambient semiring. -/
structure OrderedBlueprint where
  Coeff : Type u
  Ambient : Type v
  [coeffComm : CommMonoidWithZero Coeff]
  [ambientComm : CommSemiring Ambient]
  [order : PartialOrder Ambient]
  ι : Coeff →*₀ Ambient
  injective : Function.Injective ι
  generates : ∀ x, ∃ s : Multiset Coeff, (s.map ι).sum = x
  add_mono : ∀ {a b : Ambient}, a ≤ b → ∀ c : Ambient, a+c ≤ b+c
  mul_mono : ∀ {a b : Ambient}, a ≤ b → ∀ c : Ambient, c*a ≤ c*b
attribute [instance] OrderedBlueprint.coeffComm OrderedBlueprint.ambientComm OrderedBlueprint.order
namespace OrderedBlueprint
class UniqueWeakInverses (A : OrderedBlueprint.{u,v}) : Prop where
  unique_partner : ∀ a : A.Coeff, ∃! b : A.Coeff, 0 ≤ A.ι a + A.ι b

structure Hom (A : OrderedBlueprint.{u,v}) (B : OrderedBlueprint.{w,z}) where
  coeff : A.Coeff →*₀ B.Coeff
  ambient : A.Ambient →+* B.Ambient
  commutes : ∀ a, ambient (A.ι a) = B.ι (coeff a)
  monotone : Monotone ambient

@[ext] theorem Hom.ext {A : OrderedBlueprint.{u,v}} {B : OrderedBlueprint.{w,z}}
    {f g : Hom A B} (h : f.coeff = g.coeff) : f = g := by
  have ha : f.ambient = g.ambient := by
    ext x
    obtain ⟨s,rfl⟩ := A.generates x
    simp only [map_multiset_sum, Multiset.map_map, Function.comp_def, f.commutes, g.commutes, h]
  cases f; cases g; simp_all

/-- A value-preserving carrier wrapper isolates the extracted null predicate. -/
structure Extracted (A : OrderedBlueprint.{u,v}) where
  val : A.Coeff

/-- The extraction wrapper has exactly the original coefficient values. -/
def extractEquiv (A : OrderedBlueprint.{u,v}) : Extracted A ≃ A.Coeff where
  toFun := Extracted.val
  invFun := Extracted.mk
  left_inv _ := rfl
  right_inv _ := rfl
instance (A : OrderedBlueprint.{u,v}) : CommMonoidWithZero (Extracted A) :=
  (extractEquiv A).commMonoidWithZero

/-- Extraction preserves the underlying pointed multiplicative structure. -/
def extractMulEquiv (A : OrderedBlueprint.{u,v}) : Extracted A ≃* A.Coeff where
  __ := extractEquiv A
  map_mul' _ _ := rfl

/-- Include an extracted coefficient into its original ambient semiring. -/
def extractedInclusion (A : OrderedBlueprint.{u,v}) : Extracted A →*₀ A.Ambient :=
  A.ι.comp (extractMulEquiv A).toMonoidWithZeroHom
@[simp] theorem extractedInclusion_apply (A : OrderedBlueprint.{u,v}) (a : Extracted A) :
    extractedInclusion A a = A.ι a.val := rfl

instance (A : OrderedBlueprint.{u,v}) : Applications.Matroid.Coefficients.NullRelation (Extracted A) :=
  ⟨fun s => 0 ≤ (s.map (extractedInclusion A)).sum⟩

instance (A : OrderedBlueprint.{u,v}) [UniqueWeakInverses A] :
    Applications.Matroid.Coefficients.Band (Extracted A) where
  empty := by change 0 ≤ (0 : Multiset A.Ambient).sum; simp
  zero_cons s := by
    change (0 ≤ ((0 ::ₘ s).map (extractedInclusion A)).sum) ↔
      0 ≤ (s.map (extractedInclusion A)).sum
    simp only [Multiset.map_cons, Multiset.sum_cons, map_zero, zero_add]
  add {s t} hs ht := by
    change 0 ≤ ((s+t).map (extractedInclusion A)).sum
    rw [Multiset.map_add, Multiset.sum_add]
    have h1 : 0 ≤ (s.map (extractedInclusion A)).sum := hs
    have h2 : (s.map (extractedInclusion A)).sum ≤
        (s.map (extractedInclusion A)).sum + (t.map (extractedInclusion A)).sum := by
      simpa [add_comm] using A.add_mono ht ((s.map (extractedInclusion A)).sum)
    exact h1.trans h2
  scale a {s} hs := by
    change 0 ≤ ((s.map (a * ·)).map (extractedInclusion A)).sum
    rw [Multiset.map_map]
    simp only [Function.comp_def, map_mul]
    rw [Multiset.sum_map_mul_left]
    simpa using A.mul_mono hs (extractedInclusion A a)
  unique_partner a := by
    rcases UniqueWeakInverses.unique_partner (A := A) a.val with ⟨b,hb,hu⟩
    refine ⟨⟨b⟩,?_,?_⟩
    · change 0 ≤ ((a ::ₘ ⟨b⟩ ::ₘ 0).map (extractedInclusion A)).sum
      simpa only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
        Multiset.sum_zero, add_zero, extractedInclusion_apply] using hb
    · intro c hc
      apply (extractEquiv A).injective
      apply hu c.val
      change 0 ≤ ((a ::ₘ c ::ₘ 0).map (extractedInclusion A)).sum at hc
      simpa only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
        Multiset.sum_zero, add_zero, extractedInclusion_apply] using hc

end OrderedBlueprint

namespace OrderedBlueprint
open Applications.Matroid.Coefficients PointedMonoidSemiring

/-- The positive band embedding retains free pointed formal sums. -/
def positive (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] : OrderedBlueprint.{u,u} where
  Coeff := B
  Ambient := Free B
  coeffComm := inferInstance
  ambientComm := inferInstance
  order := PositiveBlueprint.partialOrder
  ι := generator B
  injective := generator_injective B
  generates := exists_multiset B
  add_mono := by
    rintro a b ⟨n,hn,rfl⟩ c
    exact ⟨n,hn,by ac_rfl⟩
  mul_mono := by
    rintro a b ⟨n,hn,rfl⟩ c
    exact ⟨c*n,PositiveBlueprint.null_mul c hn,mul_add c a n⟩

theorem positive_null_iff {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
    (s : Multiset B) :
    @LE.le (positive B).Ambient (positive B).order.toLE 0 (ofMultiset B s) ↔ IsNull s := by
  change PositiveBlueprint.LE 0 (ofMultiset B s) ↔ _
  rw [PositiveBlueprint.zero_le_iff, PositiveBlueprint.null_ofMultiset]

instance positive_uniqueWeakInverses (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] :
    UniqueWeakInverses (positive B) where
  unique_partner := fun (a : B) => by
    have h (b : B) :
        @LE.le (positive B).Ambient (positive B).order.toLE 0
          ((positive B).ι a + (positive B).ι b) ↔ IsNull (a ::ₘ b ::ₘ 0) := by
      change PositiveBlueprint.LE 0 (generator B a + generator B b) ↔ _
      have hs : ofMultiset B (a ::ₘ b ::ₘ 0) = generator B a + generator B b := by simp [ofMultiset]
      rw [← hs, PositiveBlueprint.zero_le_iff, PositiveBlueprint.null_ofMultiset]
    rcases Band.unique_partner a with ⟨b,hb,hu⟩
    refine ⟨b,(h b).mpr hb,?_⟩
    intro c hc
    exact hu c ((h c).mp hc)

namespace Hom
variable {A : OrderedBlueprint.{u,v}} {B : OrderedBlueprint.{w,z}} {C : OrderedBlueprint.{u₁,v₁}}
def id (A : OrderedBlueprint.{u,v}) : Hom A A where
  coeff := MonoidWithZeroHom.id _
  ambient := RingHom.id _
  commutes _ := rfl
  monotone := monotone_id

def comp (g : Hom B C) (f : Hom A B) : Hom A C where
  coeff := g.coeff.comp f.coeff
  ambient := g.ambient.comp f.ambient
  commutes a := by simp only [RingHom.comp_apply, f.commutes, g.commutes, MonoidWithZeroHom.coe_comp, Function.comp_apply]
  monotone := g.monotone.comp f.monotone

@[simp] theorem id_comp (f : Hom A B) : (id B).comp f = f := by ext a; rfl
@[simp] theorem comp_id (f : Hom A B) : f.comp (id A) = f := by ext a; rfl
theorem comp_assoc {D : OrderedBlueprint.{u₂,v₂}} (h : Hom C D) (g : Hom B C) (f : Hom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext a; rfl
end Hom
end OrderedBlueprint

namespace OrderedBlueprint
open Applications.Matroid.Coefficients PointedMonoidSemiring
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
variable {A : OrderedBlueprint.{v,w}}

/-- View a positive-source ambient map through the public free-semiring type. -/
def freeAmbient (f : Hom (positive B) A) : Free B →+* A.Ambient := f.ambient

/-- Restrict a positive-source morphism to extracted coefficient values. -/
def coefficientRestriction (f : Hom (positive B) A) : B →*₀ Extracted A :=
  (extractMulEquiv A).symm.toMonoidWithZeroHom.comp f.coeff

theorem restriction_commutes (f : Hom (positive B) A) (b : B) :
    extractedInclusion A (coefficientRestriction f b) = freeAmbient f (generator B b) :=
  (f.commutes b).symm

/-- Restriction of a positive-source blueprint map preserves null sums. -/
def restrict (f : Hom (positive B) A) : Applications.Matroid.Coefficients.Hom B (Extracted A) where
  toMonoidWithZeroHom := coefficientRestriction f
  map_null {s} hs := by
    have h : freeAmbient f 0 ≤ freeAmbient f (ofMultiset B s) :=
      f.monotone ((positive_null_iff s).mpr hs)
    change 0 ≤ ((s.map (coefficientRestriction f)).map (extractedInclusion A)).sum
    rw [Multiset.map_map]
    simp only [Function.comp_def, restriction_commutes]
    simpa only [ofMultiset, map_multiset_sum, Multiset.map_map, Function.comp_def, map_zero] using h

/-- Free extension of a null-preserving coefficient map is monotone. -/
def extend (f : Applications.Matroid.Coefficients.Hom B (Extracted A)) : Hom (positive B) A where
  coeff := (extractMulEquiv A).toMonoidWithZeroHom.comp f.toMonoidWithZeroHom
  ambient := PointedMonoidSemiring.lift ((extractedInclusion A).comp f.toMonoidWithZeroHom)
  commutes b := lift_generator _ b
  monotone := fun {x y : Free B} hxy => by
    rcases hxy with ⟨n,hn,rfl⟩
    change PointedMonoidSemiring.lift _ x ≤ PointedMonoidSemiring.lift _ (x+n)
    rw [map_add]
    have h : 0 ≤ PointedMonoidSemiring.lift
        ((extractedInclusion A).comp f.toMonoidWithZeroHom) n := by
      rw [← ofMultiset_normalForm B n, lift_ofMultiset]
      have hf := f.map_null hn
      change 0 ≤ (((normalForm B n).map f).map (extractedInclusion A)).sum at hf
      simpa only [Multiset.map_map, Function.comp_def, MonoidWithZeroHom.coe_comp] using hf
    simpa only [zero_add, add_comm] using A.add_mono h
      (PointedMonoidSemiring.lift ((extractedInclusion A).comp f.toMonoidWithZeroHom) x)

@[simp] theorem restrict_extend (f : Applications.Matroid.Coefficients.Hom B (Extracted A)) :
    restrict (extend f) = f := by ext b; rfl
@[simp] theorem extend_restrict (f : Hom (positive B) A) : extend (restrict f) = f := by
  apply Hom.ext
  rfl

/-- The positive embedding is left adjoint to null extraction on weak-inverse objects. -/
def homEquiv [UniqueWeakInverses A] :
    Hom (positive B) A ≃ Applications.Matroid.Coefficients.Hom B (Extracted A) where
  toFun := restrict
  invFun := extend
  left_inv := extend_restrict
  right_inv := restrict_extend
end OrderedBlueprint

namespace OrderedBlueprint
open Applications.Matroid.Coefficients PointedMonoidSemiring
variable (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B]

def recoveredCoeff : Extracted (positive B) →*₀ B :=
  (extractMulEquiv (positive B)).toMonoidWithZeroHom

def embeddedCoeff : B →*₀ Extracted (positive B) :=
  (extractMulEquiv (positive B)).symm.toMonoidWithZeroHom

theorem extracted_positive_null_iff (s : Multiset (Extracted (positive B))) :
    IsNull s ↔ IsNull (s.map (recoveredCoeff B)) := by
  change PositiveBlueprint.LE 0 ((s.map (extractedInclusion (positive B))).sum) ↔ _
  have he : (s.map (extractedInclusion (positive B))).sum =
      ofMultiset B (s.map (recoveredCoeff B)) := by
    rw [ofMultiset, Multiset.map_map]
    rfl
  rw [he]
  exact positive_null_iff _

/-- Null extraction from the positive embedding recovers the original coefficients. -/
def recover : Applications.Matroid.Coefficients.Hom (Extracted (positive B)) B where
  toMonoidWithZeroHom := recoveredCoeff B
  map_null := (extracted_positive_null_iff B _).mp

/-- The inverse coefficient map for recovery after positive embedding. -/
def embedRecovered : Applications.Matroid.Coefficients.Hom B (Extracted (positive B)) where
  toMonoidWithZeroHom := embeddedCoeff B
  map_null {s} hs := by
    apply (extracted_positive_null_iff B _).mpr
    rw [Multiset.map_map]
    have he : (recoveredCoeff B) ∘ (embeddedCoeff B) = id := by funext b; rfl
    change IsNull (s.map ((recoveredCoeff B) ∘ (embeddedCoeff B)))
    rw [he, Multiset.map_id]
    exact hs

@[simp] theorem recover_embedRecovered :
    (recover B).comp (embedRecovered B) = Applications.Matroid.Coefficients.Hom.id B := by ext; rfl
@[simp] theorem embedRecovered_recover :
    (embedRecovered B).comp (recover B) =
      Applications.Matroid.Coefficients.Hom.id (Extracted (positive B)) := by ext; rfl
end OrderedBlueprint

namespace PositiveBlueprint
open Applications.Matroid.Coefficients PointedMonoidSemiring
variable {B : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]

omit [Band B] in
/-- The explicit positive order is the least addition-compatible relation
containing the null generators. No fusion or positivity axiom is used. -/
theorem minimal (R : Free B → Free B → Prop)
    (add_compat : ∀ {x y}, R x y → ∀ c, R (x+c) (y+c))
    (null_gen : ∀ s : Multiset B, IsNull s → R 0 (ofMultiset B s))
    {x y : Free B} (h : LE x y) : R x y := by
  rcases h with ⟨n,hn,rfl⟩
  have h0 : R 0 n := by
    rw [← ofMultiset_normalForm B n]
    exact null_gen _ hn
  simpa [add_comm] using add_compat h0 x
end PositiveBlueprint

namespace OrderedBlueprint
open Applications.Matroid.Coefficients PointedMonoidSemiring
variable {A : OrderedBlueprint.{u,v}} {C : OrderedBlueprint.{w,z}}

def extractedCoeffMap (f : Hom A C) : Extracted A →*₀ Extracted C :=
  (extractMulEquiv C).symm.toMonoidWithZeroHom.comp
    (f.coeff.comp (extractMulEquiv A).toMonoidWithZeroHom)

theorem extractedMap_commutes (f : Hom A C) (a : Extracted A) :
    extractedInclusion C (extractedCoeffMap f a) = f.ambient (extractedInclusion A a) :=
  (f.commutes a.val).symm

/-- Null extraction acts functorially on blueprint morphisms. -/
def extractMap (f : Hom A C) : Applications.Matroid.Coefficients.Hom (Extracted A) (Extracted C) where
  toMonoidWithZeroHom := extractedCoeffMap f
  map_null {s} hs := by
    have h : f.ambient 0 ≤ f.ambient ((s.map (extractedInclusion A)).sum) := f.monotone hs
    change 0 ≤ ((s.map (extractedCoeffMap f)).map (extractedInclusion C)).sum
    rw [Multiset.map_map]
    simp only [Function.comp_def, extractedMap_commutes]
    simpa only [map_zero, map_multiset_sum, Multiset.map_map, Function.comp_def] using h

variable {B : Type u₁} {D : Type u₂} [CommMonoidWithZero B] [CommMonoidWithZero D]
  [NullRelation B] [NullRelation D] [Band B] [Band D]

/-- A band map extends to a positive ordered-blueprint map. -/
def positiveMap (f : Applications.Matroid.Coefficients.Hom B D) : Hom (positive B) (positive D) :=
  extend ((embedRecovered D).comp f)

/-- Full faithfulness of the positive embedding; both directions retain coefficients. -/
def positiveHomEquiv : Hom (positive B) (positive D) ≃ Applications.Matroid.Coefficients.Hom B D where
  toFun f := (recover D).comp (restrict f)
  invFun := positiveMap
  left_inv _ := by apply Hom.ext; rfl
  right_inv _ := by ext; rfl

@[simp] theorem positiveMap_id : positiveMap (Applications.Matroid.Coefficients.Hom.id B) = Hom.id (positive B) := by
  apply Hom.ext
  rfl

theorem positiveMap_comp {E : Type*} [CommMonoidWithZero E] [NullRelation E] [Band E]
    (g : Applications.Matroid.Coefficients.Hom D E) (f : Applications.Matroid.Coefficients.Hom B D) :
    positiveMap (g.comp f) = (positiveMap g).comp (positiveMap f) := by
  apply Hom.ext
  rfl

theorem restrict_natural_target (g : Hom A C) (f : Hom (positive B) A) :
    restrict (g.comp f) = (extractMap g).comp (restrict f) := by ext; rfl

theorem restrict_natural_source (g : Hom (positive D) A)
    (f : Applications.Matroid.Coefficients.Hom B D) :
    restrict (g.comp (positiveMap f)) = (restrict g).comp f := by ext; rfl

@[simp] theorem extractMap_id : extractMap (Hom.id A) = Applications.Matroid.Coefficients.Hom.id (Extracted A) := by ext; rfl

theorem extractMap_comp {F : OrderedBlueprint.{u₁,v₁}} (g : Hom C F) (f : Hom A C) :
    extractMap (g.comp f) = (extractMap g).comp (extractMap f) := by ext; rfl
end OrderedBlueprint

namespace OrderedBlueprint

/-- An ordinary semiring as an algebraic blueprint, with equality order. -/
def algebraic (R : Type u) [CommSemiring R] : OrderedBlueprint.{u,u} where
  Coeff := R
  Ambient := R
  coeffComm := inferInstance
  ambientComm := inferInstance
  order := { le := Eq
             le_refl := fun _ => rfl
             le_trans := fun _ _ _ => Eq.trans
             le_antisymm := fun _ _ h _ => h }
  ι := MonoidWithZeroHom.id R
  injective := Function.injective_id
  generates x := ⟨{x},by simp⟩
  add_mono := by rintro a b rfl c; rfl
  mul_mono := by rintro a b rfl c; rfl

instance algebraic_uniqueWeakInverses (R : Type u) [CommRing R] :
    UniqueWeakInverses (algebraic R) where
  unique_partner := fun (a : R) => by
    change ∃! b : R, 0 = a+b
    refine ⟨-a,by simp,?_⟩
    intro b hb
    exact eq_neg_of_add_eq_zero_right hb.symm

/-- General blueprint ambient data is not recovered by extraction. -/
def evaluation (A : OrderedBlueprint.{u,v}) [UniqueWeakInverses A] : Hom (positive (Extracted A)) A := by
  letI : Applications.Matroid.Coefficients.Band (Extracted A) := inferInstance
  exact extend (Applications.Matroid.Coefficients.Hom.id _)
end OrderedBlueprint

namespace OrderedBlueprint
open Applications.Matroid.Coefficients PointedMonoidSemiring
variable {B : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]

/-- Every finite null relation reflects through the positive embedding,
including repeated summands and an entirely zero relation. -/
theorem positive_family_iff {ι : Type*} [Fintype ι] (f : ι → B) :
    NullFamily f ↔ @LE.le (positive B).Ambient (positive B).order.toLE 0
      (ofMultiset B (Finset.univ.val.map f)) := (positive_null_iff _).symm

/-- Recovery identifies the derived weak inverse with the original band negative. -/
theorem recover_negative (a : Extracted (positive B)) :
    recover B (Band.negative a) = Band.negative (recover B a) := by
  apply Band.eq_negative
  have h := (recover B).map_null (Band.null_pair a)
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero] at h
  exact h
end OrderedBlueprint
