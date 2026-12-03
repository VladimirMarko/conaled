import Applications.Matroid.FreeBand
import Mathlib.Data.Fintype.Basic

/-! # Six normalized all-band Plücker charts

Coordinates are indexed in the order 12, 13, 14, 23, 24, 34. The point functor
is specified by normalization and the quadric before its representing band is
constructed as a quotient of signed monomials.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCharts
open Coefficients Coefficients.Band
universe u v

inductive Coordinate
  | p12 | p13 | p14 | p23 | p24 | p34
  deriving DecidableEq

instance : Fintype Coordinate :=
  ⟨{.p12, .p13, .p14, .p23, .p24, .p34}, by intro x; cases x <;> simp⟩

variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]

/-- The quadric is a formal sum, with all three summands retained. -/
def quadric (q : Coordinate → B) : Multiset B :=
  q .p12 * q .p34 ::ₘ negative 1 * q .p13 * q .p24 ::ₘ q .p14 * q .p23 ::ₘ 0

/-- Independently specified normalized chart points, including trivial bands. -/
def Chart (j : Coordinate) (B : Type u) [CommMonoidWithZero B] [NullRelation B]
    [Band B] := {q : Coordinate → B // q j = 1 ∧ IsNull (quadric q)}

theorem null_difference_iff (a b : B) :
    IsNull (a ::ₘ negative b ::ₘ 0) ↔ a = b := by
  constructor
  · intro h
    have hn := eq_negative h
    simpa only [negative_negative] using congrArg negative hn.symm
  · rintro rfl
    exact null_pair _

variable {C : Type v} [CommMonoidWithZero C] [NullRelation C] [Band C]

theorem quadric_map (f : Hom B C) (q : Coordinate → B) :
    (quadric q).map f = quadric (fun i => f (q i)) := by
  simp only [quadric, Multiset.map_cons, Multiset.map_zero, map_mul,
    f.map_bandNegative, f.map_one]

/-- Coefficient change preserves the chart equations without asserting support invariance. -/
def Chart.map {j : Coordinate} (f : Hom B C) (q : Chart j B) : Chart j C :=
  ⟨fun i => f (q.val i), by
    constructor
    · change f (q.val j) = 1
      rw [q.property.1, f.map_one]
    · rw [← quadric_map]
      exact f.map_null q.property.2⟩

@[simp] theorem Chart.map_apply {j : Coordinate} (f : Hom B C) (q : Chart j B)
    (i : Coordinate) : (q.map f).val i = f (q.val i) := rfl

/-- The homogeneous quadric relation and the selected normalization relation. -/
def relations (j : Coordinate) (s : Multiset (FreeBand.Carrier Coordinate)) : Prop :=
  s = quadric (FreeBand.generator Coordinate) ∨
    s = (FreeBand.generator Coordinate j ::ₘ negative 1 ::ₘ 0)

/-- The constructed coordinate band of the j-th normalized chart. -/
abbrev Algebra (j : Coordinate) := FreeBand.Presented (relations j)

/-- The universal coordinate sections in the constructed quotient. -/
def coordinate (j i : Coordinate) : Algebra j :=
  (NullIdeal.generated (relations j)).quotientMap (FreeBand.generator Coordinate i)

private theorem satisfies_iff (j : Coordinate) (q : Coordinate → B) :
    FreeBand.Satisfies (relations j) q ↔ q j = 1 ∧ IsNull (quadric q) := by
  have hq : (quadric (FreeBand.generator Coordinate)).map (FreeBand.evaluate q) = quadric q := by
    rw [quadric_map]
    simp only [FreeBand.evaluate_generator]
  have hn : (FreeBand.generator Coordinate j ::ₘ negative 1 ::ₘ 0).map (FreeBand.evaluate q) =
      q j ::ₘ negative 1 ::ₘ 0 := by
    simp only [Multiset.map_cons, Multiset.map_zero, FreeBand.evaluate_generator,
      Hom.map_bandNegative, Hom.map_one]
  constructor
  · intro h
    exact ⟨(null_difference_iff _ _).mp (hn ▸ h _ (Or.inr rfl)), hq ▸ h _ (Or.inl rfl)⟩
  · rintro ⟨hnorm,hnull⟩ s (rfl | rfl)
    · simpa only [hq] using hnull
    · rw [hn, null_difference_iff]
      exact hnorm

/-- All-band representability is derived from the actual presentation. -/
def homEquiv (j : Coordinate) : Hom (Algebra j) B ≃ Chart j B :=
  (FreeBand.presentedHomEquiv (relations j)).trans
    { toFun := fun q => ⟨q.val, (satisfies_iff j q.val).mp q.property⟩
      invFun := fun q => ⟨q.val, (satisfies_iff j q.val).mpr q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp] theorem homEquiv_apply (j : Coordinate) (f : Hom (Algebra j) B) (i : Coordinate) :
    (homEquiv j f).val i = f (coordinate j i) := rfl

@[simp] theorem homEquiv_symm_coordinate (j : Coordinate) (q : Chart j B) (i : Coordinate) :
    (homEquiv j).symm q (coordinate j i) = q.val i := by
  exact congrArg (fun p : Chart j B => p.val i) ((homEquiv j).apply_symm_apply q)

/-- Chart coefficient change agrees with composition of representing morphisms. -/
theorem homEquiv_natural (j : Coordinate) (f : Hom (Algebra j) B) (g : Hom B C) :
    homEquiv j (g.comp f) = (homEquiv j f).map g := rfl

/-- Coordinate normalization is an equality in the quotient carrier. -/
@[simp] theorem coordinate_self (j : Coordinate) : coordinate j j = 1 :=
  (homEquiv j (Hom.id (Algebra j))).property.1

theorem coordinate_quadric (j : Coordinate) : IsNull (quadric (coordinate j)) :=
  (homEquiv j (Hom.id (Algebra j))).property.2

/-- Killing coordinate 34 on chart 12 forces an equality of carrier monomials. -/
theorem support_equation (f : Hom (Algebra .p12) B)
    (hz : f (coordinate .p12 .p34) = 0) :
    f (coordinate .p12 .p13) * f (coordinate .p12 .p24) =
      f (coordinate .p12 .p14) * f (coordinate .p12 .p23) := by
  have h := f.map_null (coordinate_quadric .p12)
  change IsNull ((quadric (coordinate .p12)).map f) at h
  rw [quadric_map] at h
  simp only [quadric, hz, mul_zero, Coefficients.null_zero_cons] at h
  have hn : negative (f (coordinate .p12 .p13) * f (coordinate .p12 .p24)) =
      negative 1 * f (coordinate .p12 .p13) * f (coordinate .p12 .p24) := by
    rw [negative_eq_mul]
    ac_rfl
  rw [← hn, Multiset.cons_swap] at h
  exact ((null_difference_iff _ _).mp h).symm

end Applications.Matroid.PluckerCharts
