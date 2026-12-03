import Applications.Matroid.PluckerLocalization
import Applications.Matroid.BlueprintRing

/-! # Independently generated positive presentations

The multiplicative quotient carrier is shared with band presentations. Its
positive order is generated here from the original null sums and specified
relations. Comparison with the descended band nullity is proved afterwards.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.PositivePresentation
open Band
universe u v w z t
variable {A : Type u} [CommMonoidWithZero A] [NullRelation A] [Band A]
variable (R : Multiset A → Prop)

/-- Shared multiplicative congruence quotient, with independent generated nullity below. -/
def Carrier := (NullIdeal.generated R).Quotient
instance : CommMonoidWithZero (Carrier R) :=
  inferInstanceAs (CommMonoidWithZero (NullIdeal.generated R).Quotient)
def projectionMonoid : A →*₀ Carrier R := (NullIdeal.generated R).quotientMap
def underlying : Carrier R →*₀ (NullIdeal.generated R).Quotient := MonoidWithZeroHom.id _

/-- Positive relations close under finite addition and scaling, never fusion. -/
inductive Generated : Multiset (Carrier R) → Prop
  | base {s : Multiset A} : IsNull s → Generated (s.map (projectionMonoid R))
  | relation {s : Multiset A} : R s → Generated (s.map (projectionMonoid R))
  | empty : Generated 0
  | zero_cons {s} : Generated s → Generated (0 ::ₘ s)
  | zero_remove {s} : Generated (0 ::ₘ s) → Generated s
  | add {s t} : Generated s → Generated t → Generated (s+t)
  | scale (a) {s} : Generated s → Generated (s.map (a * ·))

/-- Each independent positive derivation is valid in the original quotient band. -/
theorem generated_sound {s : Multiset (Carrier R)} (h : Generated R s) :
    IsNull (s.map (underlying R)) := by
  induction h with
  | base h =>
    rw [Multiset.map_map]
    exact (NullIdeal.generated R).projection.map_null h
  | relation h =>
    rw [Multiset.map_map]
    exact (NullIdeal.generated R).null_map_iff _ |>.mpr (NullIdeal.generated_contains h)
  | empty => exact null_empty
  | zero_cons _ ih => simpa only [Multiset.map_cons, map_zero, null_zero_cons] using ih
  | zero_remove _ ih => simpa only [Multiset.map_cons, map_zero, null_zero_cons] using ih
  | add _ _ ih ik => simpa only [Multiset.map_add] using Band.add ih ik
  | scale a _ ih =>
    simpa only [Multiset.map_map, Function.comp_def, map_mul] using Band.scale (underlying R a) ih

instance : NullRelation (Carrier R) := ⟨Generated R⟩
instance : Band (Carrier R) where
  empty := Generated.empty
  zero_cons _ := ⟨Generated.zero_remove, Generated.zero_cons⟩
  add := Generated.add
  scale := Generated.scale
  unique_partner x := by
    obtain ⟨a,ha⟩ := (NullIdeal.generated R).quotientMap_surjective x
    change projectionMonoid R a = x at ha
    subst x
    refine ⟨projectionMonoid R (negative a), ?_, ?_⟩
    · exact Generated.base (Band.null_pair a)
    · intro y hy
      have hh := Band.eq_negative (generated_sound R hy)
      change underlying R y = negative ((NullIdeal.generated R).quotientMap a) at hh
      change underlying R y = negative ((NullIdeal.generated R).projection a) at hh
      rw [← (NullIdeal.generated R).projection.map_bandNegative] at hh
      exact hh

def projection : Hom A (Carrier R) where
  __ := projectionMonoid R
  map_null h := Generated.base h

def toBand : Hom (Carrier R) (NullIdeal.generated R).Quotient where
  __ := underlying R
  map_null h := generated_sound R h

/-- Substitution in the original presentation becomes equality of quotient coefficients. -/
theorem generated_complete {s : Multiset (NullIdeal.generated R).Quotient} (h : IsNull s) :
    Generated R s := by
  obtain ⟨t,rfl,ht⟩ := h
  exact ht (NullIdeal.kernel (projection R)) (fun _ hr => Generated.relation hr)

def fromBand : Hom (NullIdeal.generated R).Quotient (Carrier R) where
  __ := MonoidWithZeroHom.id _
  map_null {s} h := by
    change Generated R (s.map id)
    simpa only [Multiset.map_id] using generated_complete R h

@[simp] theorem toBand_fromBand (x : (NullIdeal.generated R).Quotient) :
    toBand R (fromBand R x) = x := rfl
@[simp] theorem fromBand_toBand (x : Carrier R) : fromBand R (toBand R x) = x := rfl

/-- Free ambient sums with the independently generated null-increment order. -/
def ordered : OrderedBlueprint.{u,u} where
  Coeff := Carrier R
  Ambient := PointedMonoidSemiring.Free (Carrier R)
  ι := PointedMonoidSemiring.generator _
  injective := PointedMonoidSemiring.generator_injective _
  generates := PointedMonoidSemiring.exists_multiset _
  order := PositiveBlueprint.partialOrder
  add_mono := by
    rintro a b ⟨n,hn,rfl⟩ c
    exact ⟨n,hn,by ac_rfl⟩
  mul_mono := by
    rintro a b ⟨n,hn,rfl⟩ c
    exact ⟨c*n,PositiveBlueprint.null_mul c hn,mul_add c a n⟩
instance : OrderedBlueprint.UniqueWeakInverses (ordered R) :=
  OrderedBlueprint.positive_uniqueWeakInverses (Carrier R)

/-- Order reflection is an explicit consequence of completeness of generated relations. -/
theorem order_null_iff (s : Multiset (Carrier R)) :
    @LE.le (ordered R).Ambient (ordered R).order.toLE 0
      (PointedMonoidSemiring.ofMultiset _ s) ↔ Generated R s :=
  OrderedBlueprint.positive_null_iff s

/-- Actual comparison maps in both directions, including the ambient free semirings. -/
def toPositive : OrderedBlueprint.Hom (ordered R) (OrderedBlueprint.positive (NullIdeal.generated R).Quotient) :=
  OrderedBlueprint.positiveMap (toBand R)
def fromPositive : OrderedBlueprint.Hom (OrderedBlueprint.positive (NullIdeal.generated R).Quotient) (ordered R) :=
  OrderedBlueprint.positiveMap (fromBand R)

theorem to_from_positive : (toPositive R).comp (fromPositive R) = OrderedBlueprint.Hom.id _ := by
  apply OrderedBlueprint.Hom.ext
  rfl
theorem from_to_positive : (fromPositive R).comp (toPositive R) = OrderedBlueprint.Hom.id _ := by
  apply OrderedBlueprint.Hom.ext
  rfl

variable {T : Type v} [CommMonoidWithZero T] [NullRelation T] [Band T]
/-- A presentation lift requires exactly the specified finite relations. -/
def lift (f : Hom A T) (hf : ∀ s, R s → IsNull (s.map f)) : Hom (Carrier R) T :=
  ((NullIdeal.homEquiv R).symm ⟨f,hf⟩).comp (toBand R)
@[simp] theorem lift_projection (f : Hom A T) (hf) (a : A) :
    lift R f hf (projection R a) = f a := rfl

/-- The generated positive presentation has the expected universal property in every band. -/
def bandHomEquiv : Hom (Carrier R) T ≃ {f : Hom A T // ∀ s, R s → IsNull (s.map f)} where
  toFun f := ⟨f.comp (projection R), fun s hs => by
    have h := f.map_null (Generated.relation hs)
    change IsNull ((s.map (projection R)).map f) at h
    rw [Multiset.map_map] at h
    exact h⟩
  invFun f := lift R f.val f.property
  left_inv f := by
    apply Hom.ext
    intro x
    obtain ⟨a,rfl⟩ := (NullIdeal.generated R).quotientMap_surjective x
    exact lift_projection R _ _ a
  right_inv f := by apply Subtype.ext; ext a; exact lift_projection R _ _ a

variable (B : OrderedBlueprint.{v,w}) [OrderedBlueprint.UniqueWeakInverses B]
/-- Ordered-blue lifts are unique into the stated weak-inverse target category. -/
def homEquiv : OrderedBlueprint.Hom (ordered R) B ≃
    {f : Hom A (OrderedBlueprint.Extracted B) // ∀ s, R s → IsNull (s.map f)} :=
  OrderedBlueprint.homEquiv.trans (bandHomEquiv R)

variable {C : OrderedBlueprint.{z,t}} [OrderedBlueprint.UniqueWeakInverses C]
theorem homEquiv_natural (f : OrderedBlueprint.Hom (ordered R) B) (g : OrderedBlueprint.Hom B C) :
    (homEquiv R C (g.comp f)).val =
      (OrderedBlueprint.extractMap g).comp (homEquiv R B f).val := by
  apply Hom.ext
  intro a
  rfl

/-- Every order relation follows from the specified generators under positive order rules. -/
theorem order_minimal
    (P : (ordered R).Ambient → (ordered R).Ambient → Prop)
    (refl : ∀ x, P x x) (trans : ∀ {x y z}, P x y → P y z → P x z)
    (add : ∀ {x y}, P x y → ∀ c, P (x+c) (y+c))
    (mul : ∀ {x y}, P x y → ∀ c, P (c*x) (c*y))
    (base : ∀ s : Multiset A, IsNull s → P 0 (PointedMonoidSemiring.ofMultiset _ (s.map (projectionMonoid R))))
    (relation : ∀ s : Multiset A, R s → P 0 (PointedMonoidSemiring.ofMultiset _ (s.map (projectionMonoid R))))
    {x y : (ordered R).Ambient} (h : x ≤ y) : P x y := by
  apply PositiveBlueprint.minimal P add ?_ h
  intro s hs
  change Generated R s at hs
  induction hs with
  | base hs => exact base _ hs
  | relation hs => exact relation _ hs
  | empty => exact refl 0
  | zero_cons _ ih => simpa using ih
  | zero_remove _ ih => simpa using ih
  | @add s t _ _ ih ik =>
    rw [PointedMonoidSemiring.ofMultiset_add]
    exact trans ih (by simpa only [zero_add, add_zero, add_comm] using add ik (PointedMonoidSemiring.ofMultiset _ s))
  | scale a _ ih =>
    have hm := mul ih (PointedMonoidSemiring.generator (Carrier R) a)
    simpa only [mul_zero, PointedMonoidSemiring.ofMultiset, Multiset.map_map,
      Function.comp_def, map_mul, Multiset.sum_map_mul_left] using hm

/-- Isomorphism of the independent order-equation ring quotients. -/
def blueprintRingEquiv : OrderedBlueprint.RingExtension.Extension (ordered R) ≃+*
    OrderedBlueprint.RingExtension.Extension (OrderedBlueprint.positive (NullIdeal.generated R).Quotient) := by
  apply RingEquiv.ofRingHom (OrderedBlueprint.RingExtension.map (toPositive R))
    (OrderedBlueprint.RingExtension.map (fromPositive R))
  · rw [← OrderedBlueprint.RingExtension.map_comp, to_from_positive, OrderedBlueprint.RingExtension.map_id]
  · rw [← OrderedBlueprint.RingExtension.map_comp, from_to_positive, OrderedBlueprint.RingExtension.map_id]

/-- Independent positive relations and the band null-equation ring route agree. -/
def ringEquiv : OrderedBlueprint.RingExtension.Extension (ordered R) ≃+*
    UniversalRing.Extension (NullIdeal.generated R).Quotient :=
  (blueprintRingEquiv R).trans (OrderedBlueprint.RingExtension.positiveRingEquiv _)

@[simp] theorem ringEquiv_generator (a : A) :
    ringEquiv R (OrderedBlueprint.RingExtension.unitCoeff (ordered R) (projectionMonoid R a)) =
      UniversalRing.unit _ ((NullIdeal.generated R).quotientMap a) := by
  change OrderedBlueprint.RingExtension.positiveRingEquiv _
    (OrderedBlueprint.RingExtension.map (toPositive R)
      (OrderedBlueprint.RingExtension.unitCoeff (ordered R) (projectionMonoid R a))) = _
  rw [OrderedBlueprint.RingExtension.map_unit, OrderedBlueprint.RingExtension.positiveRingEquiv_unit]
  rfl

/-- The independently generated positive order reflects the original quotient order. -/
theorem order_iff (x y : (ordered R).Ambient) :
    (toPositive R).ambient x ≤ (toPositive R).ambient y ↔ x ≤ y := by
  constructor
  · intro h
    have he := (fromPositive R).monotone h
    have hx := congrArg (fun f : OrderedBlueprint.Hom (ordered R) (ordered R) => f.ambient x) (from_to_positive R)
    have hy := congrArg (fun f : OrderedBlueprint.Hom (ordered R) (ordered R) => f.ambient y) (from_to_positive R)
    change (fromPositive R).ambient ((toPositive R).ambient x) = x at hx
    change (fromPositive R).ambient ((toPositive R).ambient y) = y at hy
    rw [hx,hy] at he
    exact he
  · intro h; exact (toPositive R).monotone h

theorem generated_iff (s : Multiset (Carrier R)) : Generated R s ↔ IsNull (s.map (underlying R)) := by
  constructor
  · exact generated_sound R
  · intro h
    have he : s.map (underlying R) = (s : Multiset (NullIdeal.generated R).Quotient) := Multiset.map_id _
    rw [he] at h
    exact generated_complete R h

end Applications.Matroid.Coefficients.PositivePresentation

namespace Applications.Matroid.PositivePluckerCharts
open Coefficients PluckerCharts
universe u v w z t
abbrev Algebra (j : Coordinate) := PositivePresentation.Carrier (relations j)
def coordinate (j i : Coordinate) : Algebra j :=
  PositivePresentation.projectionMonoid (relations j) (FreeBand.generator Coordinate i)
abbrev ordered (j : Coordinate) := PositivePresentation.ordered (relations j)

variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
/-- The independent positive presentation represents the same independently specified chart. -/
def bandHomEquiv (j : Coordinate) : Hom (Algebra j) B ≃ Chart j B :=
  ({ toFun := fun f => f.comp (PositivePresentation.fromBand (relations j))
     invFun := fun f => f.comp (PositivePresentation.toBand (relations j))
     left_inv := fun f => by apply Hom.ext; intro a; rfl
     right_inv := fun f => by apply Hom.ext; intro a; rfl } :
       Hom (Algebra j) B ≃ Hom (PluckerCharts.Algebra j) B).trans (PluckerCharts.homEquiv j)
@[simp] theorem bandHomEquiv_apply (j : Coordinate) (f : Hom (Algebra j) B) (i : Coordinate) :
    (bandHomEquiv j f).val i = f (coordinate j i) := rfl
@[simp] theorem bandHomEquiv_symm_coordinate (j : Coordinate) (q : Chart j B) (i : Coordinate) :
    (bandHomEquiv j).symm q (coordinate j i) = q.val i :=
  congrArg (fun q : Chart j B => q.val i) ((bandHomEquiv j).apply_symm_apply q)

variable (T : OrderedBlueprint.{v,w}) [OrderedBlueprint.UniqueWeakInverses T]
/-- Native ordered-blue targets need unique weak inverses, with both universes independent. -/
def homEquiv (j : Coordinate) : OrderedBlueprint.Hom (ordered j) T ≃
    Chart j (OrderedBlueprint.Extracted T) :=
  OrderedBlueprint.homEquiv.trans (bandHomEquiv j)
@[simp] theorem homEquiv_coordinate (j : Coordinate) (f : OrderedBlueprint.Hom (ordered j) T) (i : Coordinate) :
    ((homEquiv T j f).val i).val = f.coeff (coordinate j i) := rfl

variable {U : OrderedBlueprint.{z,t}} [OrderedBlueprint.UniqueWeakInverses U]
theorem homEquiv_natural (j : Coordinate) (f : OrderedBlueprint.Hom (ordered j) T)
    (g : OrderedBlueprint.Hom T U) :
    homEquiv U j (g.comp f) = (homEquiv T j f).map (OrderedBlueprint.extractMap g) := rfl

/-- Actual denominator localization of the independently generated chart. -/
def OverlapCarrier (j k : Coordinate) := BandLocalization.Carrier (Submonoid.powers (coordinate j k))
instance (j k : Coordinate) : CommMonoidWithZero (OverlapCarrier j k) :=
  inferInstanceAs (CommMonoidWithZero (BandLocalization.Carrier (Submonoid.powers (coordinate j k))))
instance (j k : Coordinate) : NullRelation (OverlapCarrier j k) :=
  inferInstanceAs (NullRelation (BandLocalization.Carrier (Submonoid.powers (coordinate j k))))
instance (j k : Coordinate) : Band (OverlapCarrier j k) :=
  inferInstanceAs (Band (BandLocalization.Carrier (Submonoid.powers (coordinate j k))))

def overlapUnit (j k : Coordinate) : Hom (Algebra j) (OverlapCarrier j k) := BandLocalization.unit _
def overlapCoordinate (j k i : Coordinate) : OverlapCarrier j k := overlapUnit j k (coordinate j i)

/-- The localized positive order is generated by common-denominator null numerators. -/
def overlapOrdered (j k : Coordinate) : OrderedBlueprint where
  Coeff := OverlapCarrier j k
  Ambient := PointedMonoidSemiring.Free (OverlapCarrier j k)
  ι := PointedMonoidSemiring.generator _
  injective := PointedMonoidSemiring.generator_injective _
  generates := PointedMonoidSemiring.exists_multiset _
  order := PositiveBlueprint.partialOrder
  add_mono := by
    rintro a b ⟨n,hn,rfl⟩ c
    exact ⟨n,hn,by ac_rfl⟩
  mul_mono := by
    rintro a b ⟨n,hn,rfl⟩ c
    exact ⟨c*n,PositiveBlueprint.null_mul c hn,mul_add c a n⟩
instance (j k : Coordinate) : OrderedBlueprint.UniqueWeakInverses (overlapOrdered j k) :=
  OrderedBlueprint.positive_uniqueWeakInverses (OverlapCarrier j k)

/-- This characterization keeps the extra denominator multiplier needed without cancellation. -/
theorem overlap_null_iff (j k : Coordinate) (s : Multiset (OverlapCarrier j k)) :
    IsNull s ↔ ∃ d : Submonoid.powers (coordinate j k), ∃ t : Multiset (Algebra j),
      PositivePresentation.Generated (relations j) t ∧
        BandLocalization.Numerators (Submonoid.powers (coordinate j k)) d s t := Iff.rfl

/-- The ordered-blue localization lift is null preserving by actual denominator clearing. -/
def overlapBandHomEquiv (j k : Coordinate) : Hom (OverlapCarrier j k) B ≃ OverlapPoint j k B :=
  (BandLocalization.homEquiv (Submonoid.powers (coordinate j k))).trans
    { toFun := fun f => ⟨bandHomEquiv j f.val, (isUnit_powers_iff f.val _).mp f.property⟩
      invFun := fun q => ⟨(bandHomEquiv j).symm q.val,
        (isUnit_powers_iff _ _).mpr (by simpa only [bandHomEquiv_symm_coordinate] using q.property)⟩
      left_inv := fun f => by apply Subtype.ext; exact (bandHomEquiv j).symm_apply_apply f.val
      right_inv := fun q => by apply Subtype.ext; exact (bandHomEquiv j).apply_symm_apply q.val }

def overlapHomEquiv (j k : Coordinate) : OrderedBlueprint.Hom (overlapOrdered j k) T ≃
    OverlapPoint j k (OrderedBlueprint.Extracted T) :=
  OrderedBlueprint.homEquiv.trans (overlapBandHomEquiv j k)

@[simp] theorem overlapBandHomEquiv_coordinate (j k : Coordinate) (f : Hom (OverlapCarrier j k) B)
    (i : Coordinate) : (overlapBandHomEquiv j k f).val.val i = f (overlapCoordinate j k i) := rfl
@[simp] theorem overlapBandHomEquiv_symm_coordinate (j k : Coordinate) (q : OverlapPoint j k B)
    (i : Coordinate) : (overlapBandHomEquiv j k).symm q (overlapCoordinate j k i) = q.val.val i :=
  congrArg (fun q : OverlapPoint j k B => q.val.val i) ((overlapBandHomEquiv j k).apply_symm_apply q)

theorem overlapHomEquiv_natural (j k : Coordinate) (f : OrderedBlueprint.Hom (overlapOrdered j k) T)
    (g : OrderedBlueprint.Hom T U) :
    overlapHomEquiv U j k (g.comp f) = (overlapHomEquiv T j k f).map (OrderedBlueprint.extractMap g) := rfl

/-- Compare actual localization carriers by their independently proved point properties. -/
def overlapToBand (j k : Coordinate) : Hom (OverlapCarrier j k) (OverlapAlgebra j k) :=
  (overlapBandHomEquiv j k).symm (PluckerCharts.overlapHomEquiv j k (Hom.id _))
def overlapFromBand (j k : Coordinate) : Hom (OverlapAlgebra j k) (OverlapCarrier j k) :=
  (PluckerCharts.overlapHomEquiv j k).symm (overlapBandHomEquiv j k (Hom.id _))
@[simp] theorem overlapToBand_coordinate (j k i : Coordinate) :
    overlapToBand j k (overlapCoordinate j k i) = PluckerCharts.overlapCoordinate j k i :=
  overlapBandHomEquiv_symm_coordinate _ _ _ _
@[simp] theorem overlapFromBand_coordinate (j k i : Coordinate) :
    overlapFromBand j k (PluckerCharts.overlapCoordinate j k i) = overlapCoordinate j k i :=
  PluckerCharts.overlapHomEquiv_symm_coordinate _ _ _ _

theorem overlap_from_to (j k : Coordinate) : (overlapFromBand j k).comp (overlapToBand j k) = Hom.id _ := by
  apply (overlapBandHomEquiv j k).injective
  apply Subtype.ext
  apply Subtype.ext
  funext i
  simp only [overlapBandHomEquiv_coordinate, Hom.comp_apply, overlapToBand_coordinate,
    overlapFromBand_coordinate, Hom.id_apply]
theorem overlap_to_from (j k : Coordinate) : (overlapToBand j k).comp (overlapFromBand j k) = Hom.id _ := by
  apply (PluckerCharts.overlapHomEquiv j k).injective
  apply Subtype.ext
  apply Subtype.ext
  funext i
  simp only [PluckerCharts.overlapHomEquiv_apply, Hom.comp_apply, overlapFromBand_coordinate,
    overlapToBand_coordinate, Hom.id_apply]

def overlapToPositive (j k : Coordinate) : OrderedBlueprint.Hom (overlapOrdered j k)
    (OrderedBlueprint.positive (OverlapAlgebra j k)) := OrderedBlueprint.positiveMap (overlapToBand j k)
def overlapFromPositive (j k : Coordinate) : OrderedBlueprint.Hom
    (OrderedBlueprint.positive (OverlapAlgebra j k)) (overlapOrdered j k) :=
  OrderedBlueprint.positiveMap (overlapFromBand j k)

theorem overlap_to_from_positive (j k : Coordinate) :
    (overlapToPositive j k).comp (overlapFromPositive j k) = OrderedBlueprint.Hom.id _ := by
  rw [overlapToPositive, overlapFromPositive, ← OrderedBlueprint.positiveMap_comp, overlap_to_from]
  apply OrderedBlueprint.Hom.ext
  rfl
theorem overlap_from_to_positive (j k : Coordinate) :
    (overlapFromPositive j k).comp (overlapToPositive j k) = OrderedBlueprint.Hom.id _ := by
  rw [overlapToPositive, overlapFromPositive, ← OrderedBlueprint.positiveMap_comp, overlap_from_to]
  apply OrderedBlueprint.Hom.ext
  rfl

/-- Order-equation ring extension commutes with the independent overlap comparison. -/
def overlapRingEquiv (j k : Coordinate) :
    OrderedBlueprint.RingExtension.Extension (overlapOrdered j k) ≃+*
      UniversalRing.Extension (OverlapAlgebra j k) :=
  (RingEquiv.ofRingHom (OrderedBlueprint.RingExtension.map (overlapToPositive j k))
    (OrderedBlueprint.RingExtension.map (overlapFromPositive j k)) (by
      rw [← OrderedBlueprint.RingExtension.map_comp, overlap_to_from_positive, OrderedBlueprint.RingExtension.map_id]) (by
      rw [← OrderedBlueprint.RingExtension.map_comp, overlap_from_to_positive, OrderedBlueprint.RingExtension.map_id])).trans
    (OrderedBlueprint.RingExtension.positiveRingEquiv _)

@[simp] theorem overlapRingEquiv_coordinate (j k i : Coordinate) :
    overlapRingEquiv j k (OrderedBlueprint.RingExtension.unitCoeff _ (overlapCoordinate j k i)) =
      UniversalRing.unit _ (PluckerCharts.overlapCoordinate j k i) := by
  change OrderedBlueprint.RingExtension.positiveRingEquiv _
    (OrderedBlueprint.RingExtension.map (overlapToPositive j k)
      (OrderedBlueprint.RingExtension.unitCoeff _ (overlapCoordinate j k i))) = _
  rw [OrderedBlueprint.RingExtension.map_unit, OrderedBlueprint.RingExtension.positiveRingEquiv_unit]
  exact congrArg (UniversalRing.unit _) (overlapToBand_coordinate j k i)

end Applications.Matroid.PositivePluckerCharts
