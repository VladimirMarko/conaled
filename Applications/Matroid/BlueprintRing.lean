import Applications.Matroid.PositiveBlueprint
import Applications.Matroid.CoefficientRing
/-! # Ring extension by ordered-blueprint relations

This quotient is constructed independently of the band universal ring. It
imposes every ambient inequality as an equation between finite coefficient
sums. Its universal property is identified with genuine blueprint morphisms
into equality-order rings, then compared naturally with the positive band route.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace OrderedBlueprint.RingExtension
open Applications.Matroid.Coefficients
variable (A : OrderedBlueprint)

/-- A coefficient map sending every ambient inequality to equality. -/
structure OrderMap {R : Type*} [CommRing R] where
  coeff : A.Coeff →*₀ R
  order_eq : ∀ s t : Multiset A.Coeff,
    (s.map A.ι).sum ≤ (t.map A.ι).sum → (s.map coeff).sum = (t.map coeff).sum


/-- The ideal imposing all ambient order relations as additive equations. -/
def relationIdeal : Ideal (PointedMonoidAlgebra.Extension A.Coeff) :=
  Ideal.span {x | ∃ s t : Multiset A.Coeff, (s.map A.ι).sum ≤ (t.map A.ι).sum ∧
    x = (s.map (PointedMonoidAlgebra.unit A.Coeff)).sum -
      (t.map (PointedMonoidAlgebra.unit A.Coeff)).sum}
/-- The actual ring quotient by the blueprint order equations. -/
abbrev Extension := PointedMonoidAlgebra.Extension A.Coeff ⧸ relationIdeal A

/-- The coefficient generators of the order-equation quotient. -/
def unitCoeff : A.Coeff →*₀ Extension A :=
  (Ideal.Quotient.mk (relationIdeal A)).toMonoidWithZeroHom.comp
    (PointedMonoidAlgebra.unit A.Coeff)

/-- All ambient inequalities become equations in the quotient. -/
def unit : OrderMap A (R := Extension A) where
  coeff := unitCoeff A
  order_eq s t h := by
    have hz : Ideal.Quotient.mk (relationIdeal A)
        ((s.map (PointedMonoidAlgebra.unit A.Coeff)).sum -
          (t.map (PointedMonoidAlgebra.unit A.Coeff)).sum) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨s,t,h,rfl⟩)
    change Ideal.Quotient.mk (relationIdeal A) (s.map (PointedMonoidAlgebra.unit A.Coeff)).sum -
      Ideal.Quotient.mk (relationIdeal A) (t.map (PointedMonoidAlgebra.unit A.Coeff)).sum = 0 at hz
    have he := sub_eq_zero.mp hz
    have hs := map_multiset_sum (M := PointedMonoidAlgebra.Extension A.Coeff) (N := Extension A)
      (Ideal.Quotient.mk (relationIdeal A)).toAddMonoidHom (s.map (PointedMonoidAlgebra.unit A.Coeff))
    have ht := map_multiset_sum (M := PointedMonoidAlgebra.Extension A.Coeff) (N := Extension A)
      (Ideal.Quotient.mk (relationIdeal A)).toAddMonoidHom (t.map (PointedMonoidAlgebra.unit A.Coeff))
    have result := hs.symm.trans (he.trans ht)
    rw [Multiset.map_map, Multiset.map_map] at result
    exact result

variable {A} {R : Type*} [CommRing R]
@[ext] theorem OrderMap.ext {f g : OrderMap A (R := R)} (h : f.coeff = g.coeff) : f = g := by
  cases f; cases g; simp_all

/-- Extend an order-respecting coefficient map through the actual quotient. -/
def lift (f : OrderMap A (R := R)) : Extension A →+* R :=
  Ideal.Quotient.lift (relationIdeal A) (PointedMonoidAlgebra.lift f.coeff) (by
    change relationIdeal A ≤ RingHom.ker (PointedMonoidAlgebra.lift f.coeff)
    apply Ideal.span_le.mpr
    rintro x ⟨s,t,h,rfl⟩
    change PointedMonoidAlgebra.lift f.coeff (_-_) = 0
    rw [RingHom.map_sub, sub_eq_zero]
    simp only [map_multiset_sum, Multiset.map_map, Function.comp_def, PointedMonoidAlgebra.lift_unit]
    exact f.order_eq s t h)

@[simp] theorem lift_unit (f : OrderMap A (R := R)) (a : A.Coeff) :
    lift f (unitCoeff A a) = f.coeff a := PointedMonoidAlgebra.lift_unit _ _

@[ext] theorem hom_ext {f g : Extension A →+* R}
    (h : ∀ a, f (unitCoeff A a) = g (unitCoeff A a)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply PointedMonoidAlgebra.hom_ext
  exact h

/-- Restrict a ring map to the coefficient generators. -/
def restrict (f : Extension A →+* R) : OrderMap A (R := R) where
  coeff := f.toMonoidWithZeroHom.comp (unitCoeff A)
  order_eq s t h := by
    have he := congrArg f ((unit A).order_eq s t h)
    have hs := map_multiset_sum (M := Extension A) (N := R) f.toAddMonoidHom (s.map (unit A).coeff)
    have ht := map_multiset_sum (M := Extension A) (N := R) f.toAddMonoidHom (t.map (unit A).coeff)
    have result := hs.symm.trans (he.trans ht)
    rw [Multiset.map_map, Multiset.map_map] at result
    exact result

/-- The order-equation quotient universal property, proved from its generators. -/
def homEquiv : (Extension A →+* R) ≃ OrderMap A (R := R) where
  toFun := restrict
  invFun := lift
  left_inv _ := by apply hom_ext; intro a; exact lift_unit _ a
  right_inv _ := by apply OrderMap.ext; ext a; exact lift_unit _ a
end OrderedBlueprint.RingExtension

namespace OrderedBlueprint.RingExtension
open Applications.Matroid.Coefficients PointedMonoidSemiring
variable {B : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]
variable {R : Type*} [CommRing R]

def positiveToHom (f : OrderMap (positive B) (R := R)) :
    Applications.Matroid.Coefficients.Hom B R where
  toMonoidWithZeroHom := f.coeff
  map_null {s} hs := by
    have hp := (positive_null_iff s).mpr hs
    have he := f.order_eq 0 s hp
    simp only [Multiset.map_zero, Multiset.sum_zero] at he
    exact he.symm

def positiveFromHom (f : Applications.Matroid.Coefficients.Hom B R) :
    OrderMap (positive B) (R := R) where
  coeff := f.toMonoidWithZeroHom
  order_eq := fun (s t : Multiset B) h => by
    change PositiveBlueprint.LE (ofMultiset B s) (ofMultiset B t) at h
    rcases h with ⟨n,hn,he⟩
    have hn0 : PointedMonoidSemiring.lift f.toMonoidWithZeroHom n = 0 := by
      rw [← ofMultiset_normalForm B n, lift_ofMultiset]
      exact f.map_null hn
    have he' := congrArg (PointedMonoidSemiring.lift f.toMonoidWithZeroHom) he
    rw [map_add, hn0, add_zero, lift_ofMultiset, lift_ofMultiset] at he'
    exact he'.symm

def positiveOrderMapEquiv : OrderMap (positive B) (R := R) ≃
    Applications.Matroid.Coefficients.Hom B R where
  toFun := positiveToHom
  invFun := positiveFromHom
  left_inv _ := by apply OrderMap.ext; rfl
  right_inv _ := by ext; rfl

/-- The independently constructed order-equation quotient maps to the band quotient. -/
def toBandRing (B : Type*) [CommMonoidWithZero B] [NullRelation B] [Band B] :
    Extension (positive B) →+* UniversalRing.Extension B :=
  lift (R := UniversalRing.Extension B) (positiveFromHom (UniversalRing.unit B))

/-- Null equations hold in the independently constructed blueprint quotient. -/
def fromBandRing (B : Type*) [CommMonoidWithZero B] [NullRelation B] [Band B] :
    UniversalRing.Extension B →+* Extension (positive B) :=
  UniversalRing.lift (R := Extension (positive B)) (positiveToHom (unit (positive B)))

@[simp] theorem toBandRing_unit (b : B) :
    toBandRing B (unitCoeff (positive B) b) = UniversalRing.unit B b := lift_unit _ _

@[simp] theorem fromBandRing_unit (b : B) :
    fromBandRing B (UniversalRing.unit B b) = unitCoeff (positive B) b := UniversalRing.lift_unit _ _

/-- Positive blueprint and band ring extensions agree by their proved universal properties. -/
def positiveRingEquiv (B : Type*) [CommMonoidWithZero B] [NullRelation B] [Band B] :
    Extension (positive B) ≃+* UniversalRing.Extension B where
  __ := toBandRing B
  invFun := fromBandRing B
  left_inv x := by
    have h : (fromBandRing B).comp (toBandRing B) = RingHom.id (Extension (positive B)) := by
      apply hom_ext (R := Extension (positive B))
      intro b
      change fromBandRing B (toBandRing B (unitCoeff (positive B) (b : B))) = _
      exact congrArg (fromBandRing B) (toBandRing_unit (B := B) b) |>.trans (fromBandRing_unit (B := B) b)
    exact RingHom.congr_fun h x
  right_inv x := by
    have h : (toBandRing B).comp (fromBandRing B) = RingHom.id (UniversalRing.Extension B) := by
      apply UniversalRing.hom_ext (R := UniversalRing.Extension B)
      intro b
      simp
    exact RingHom.congr_fun h x
end OrderedBlueprint.RingExtension

namespace OrderedBlueprint.RingExtension
variable {A C D : OrderedBlueprint} {R : Type*} [CommRing R]

/-- Pull back the requirement that all ambient order relations become equalities. -/
def pullback (g : Hom A C) (f : OrderMap C (R := R)) : OrderMap A (R := R) where
  coeff := f.coeff.comp g.coeff
  order_eq s t h := by
    have hg := g.monotone h
    simp only [map_multiset_sum, Multiset.map_map, Function.comp_def] at hg
    have hc : (fun x : A.Coeff => g.ambient (A.ι x)) = (fun x => C.ι (g.coeff x)) :=
      funext g.commutes
    rw [hc] at hg
    have he := f.order_eq (s.map g.coeff) (t.map g.coeff) (by
      simpa only [Multiset.map_map, Function.comp_def] using hg)
    rw [Multiset.map_map, Multiset.map_map] at he
    exact he

/-- A blueprint morphism induces a ring map between the order-equation quotients. -/
def map (g : Hom A C) : Extension A →+* Extension C :=
  lift (R := Extension C) (pullback g (unit C))

@[simp] theorem map_unit (g : Hom A C) (a : A.Coeff) :
    map g (unitCoeff A a) = unitCoeff C (g.coeff a) := lift_unit _ _

@[simp] theorem map_id : map (Hom.id A) = RingHom.id (Extension A) := by
  apply hom_ext (R := Extension A)
  intro a
  simp [Hom.id]

theorem map_comp (g : Hom C D) (f : Hom A C) : map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext (R := Extension D)
  intro a
  simp [Hom.comp]

theorem lift_natural_source (g : Hom A C) (f : OrderMap C (R := R)) :
    lift (pullback g f) = (lift f).comp (map g) := by
  apply hom_ext
  intro a
  simp [pullback]

variable {B E : Type*} [CommMonoidWithZero B] [CommMonoidWithZero E]
  [Applications.Matroid.Coefficients.NullRelation B] [Applications.Matroid.Coefficients.NullRelation E]
  [Applications.Matroid.Coefficients.Band B] [Applications.Matroid.Coefficients.Band E]

/-- The independently proved ring-route isomorphism commutes with coefficient change. -/
theorem positiveRingEquiv_natural (f : Applications.Matroid.Coefficients.Hom B E) :
    (positiveRingEquiv E).toRingHom.comp (map (positiveMap f)) =
      (Applications.Matroid.Coefficients.UniversalRing.map f).comp (positiveRingEquiv B).toRingHom := by
  apply hom_ext (R := Applications.Matroid.Coefficients.UniversalRing.Extension E)
  intro b
  change toBandRing E (map (positiveMap f) (unitCoeff (positive B) b)) =
    Applications.Matroid.Coefficients.UniversalRing.map f (toBandRing B (unitCoeff (positive B) b))
  exact (congrArg (toBandRing E) (map_unit (positiveMap f) b)).trans
    ((toBandRing_unit (B := E) (f b)).trans
      ((Applications.Matroid.Coefficients.UniversalRing.map_unit f b).symm.trans
        (congrArg (Applications.Matroid.Coefficients.UniversalRing.map f)
          (toBandRing_unit (B := B) b).symm)))

end OrderedBlueprint.RingExtension

namespace OrderedBlueprint.RingExtension
open PointedMonoidSemiring
variable {A : OrderedBlueprint} {R : Type*} [CommRing R]

/-- Evaluation is independent of the chosen additive presentation because equality
is an ambient order relation in both directions. -/
def OrderMap.evaluate (f : OrderMap A (R := R)) (x : A.Ambient) : R :=
  ((Classical.choose (A.generates x)).map f.coeff).sum

theorem OrderMap.evaluate_sum (f : OrderMap A (R := R)) (s : Multiset A.Coeff) :
    f.evaluate (s.map A.ι).sum = (s.map f.coeff).sum := by
  apply f.order_eq
  exact le_of_eq (Classical.choose_spec (A.generates (s.map A.ι).sum))

private theorem sum_product {M S : Type*} [CommMonoidWithZero M] [CommSemiring S]
    (f : M →*₀ S) (s t : Multiset M) :
    ((s.bind fun b => t.map (b * ·)).map f).sum = (s.map f).sum * (t.map f).sum := by
  rw [← lift_ofMultiset f, ← ofMultiset_mul, map_mul, lift_ofMultiset, lift_ofMultiset]

def OrderMap.ambient (f : OrderMap A (R := R)) : A.Ambient →+* R where
  toFun := f.evaluate
  map_zero' := by simpa only [Multiset.map_zero, Multiset.sum_zero] using f.evaluate_sum 0
  map_one' := by simpa using f.evaluate_sum {1}
  map_add' x y := by
    obtain ⟨s,rfl⟩ := A.generates x
    obtain ⟨t,rfl⟩ := A.generates y
    rw [← Multiset.sum_add, ← Multiset.map_add, f.evaluate_sum, f.evaluate_sum, f.evaluate_sum,
      Multiset.map_add, Multiset.sum_add]
  map_mul' x y := by
    obtain ⟨s,rfl⟩ := A.generates x
    obtain ⟨t,rfl⟩ := A.generates y
    rw [← sum_product A.ι, f.evaluate_sum, sum_product f.coeff, f.evaluate_sum, f.evaluate_sum]

def OrderMap.toBlueprintHom (f : OrderMap A (R := R)) : Hom A (algebraic R) where
  coeff := f.coeff
  ambient := f.ambient
  commutes a := by
    change f.evaluate (A.ι a) = f.coeff a
    simpa only [Multiset.map_singleton, Multiset.sum_singleton] using f.evaluate_sum {a}
  monotone := by
    intro x y h
    change f.evaluate x = f.evaluate y
    obtain ⟨s,rfl⟩ := A.generates x
    obtain ⟨t,rfl⟩ := A.generates y
    rw [f.evaluate_sum, f.evaluate_sum]
    exact f.order_eq s t h

def algebraicAmbient (f : Hom A (algebraic R)) : A.Ambient →+* R := f.ambient
def algebraicCoeff (f : Hom A (algebraic R)) : A.Coeff →*₀ R := f.coeff

def ofBlueprintHom (f : Hom A (algebraic R)) : OrderMap A (R := R) where
  coeff := algebraicCoeff f
  order_eq s t h := by
    have he := f.monotone h
    change algebraicAmbient f (s.map A.ι).sum =
      algebraicAmbient f (t.map A.ι).sum at he
    simp only [map_multiset_sum, Multiset.map_map, Function.comp_def] at he
    have hc : (fun x : A.Coeff => algebraicAmbient f (A.ι x)) = (fun x => algebraicCoeff f x) := funext f.commutes
    rw [hc] at he
    exact he

/-- Turning all ambient inequalities into equations is exactly a blueprint map
into the equality-order presentation of an ordinary ring. -/
def blueprintHomEquiv : OrderMap A (R := R) ≃ Hom A (algebraic R) where
  toFun := OrderMap.toBlueprintHom
  invFun := ofBlueprintHom
  left_inv _ := by apply OrderMap.ext; rfl
  right_inv _ := by apply Hom.ext; rfl

/-- Ring extension is universal for maps to equality-order ring blueprints. -/
def universalBlueprintHomEquiv : (Extension A →+* R) ≃ Hom A (algebraic R) :=
  homEquiv.trans blueprintHomEquiv
end OrderedBlueprint.RingExtension

namespace OrderedBlueprint.RingExtension
variable {A : OrderedBlueprint} {R S : Type*} [CommRing R] [CommRing S]

def OrderMap.postcomp (f : OrderMap A (R := R)) (g : R →+* S) : OrderMap A (R := S) where
  coeff := g.toMonoidWithZeroHom.comp f.coeff
  order_eq s t h := by
    have he := congrArg g (f.order_eq s t h)
    rw [map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map] at he
    exact he

theorem lift_natural_target (f : OrderMap A (R := R)) (g : R →+* S) :
    g.comp (lift f) = lift (f.postcomp g) := by
  apply hom_ext
  intro a
  simp [OrderMap.postcomp]

variable {B : Type*} [CommMonoidWithZero B]
  [Applications.Matroid.Coefficients.NullRelation B] [Applications.Matroid.Coefficients.Band B]

@[simp] theorem positiveRingEquiv_unit (b : B) :
    positiveRingEquiv B (unitCoeff (positive B) b) =
      Applications.Matroid.Coefficients.UniversalRing.unit B b := toBandRing_unit b

@[simp] theorem positiveRingEquiv_symm_unit (b : B) :
    (positiveRingEquiv B).symm (Applications.Matroid.Coefficients.UniversalRing.unit B b) =
      unitCoeff (positive B) b := fromBandRing_unit b
end OrderedBlueprint.RingExtension
