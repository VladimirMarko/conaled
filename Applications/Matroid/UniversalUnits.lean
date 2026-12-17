import Applications.Matroid.UniversalIdyll
import Applications.Matroid.ExchangeComponents
import Applications.Matroid.Rescaling

/-! # Unit generators for the universal strong idyll -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients

namespace Coefficients
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

def signUnit (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F] : Fˣ :=
  Units.mk0 Tract.epsilon Tract.epsilon_ne_zero

/-- Restrict a coefficient map to units, including over bands with zero divisors. -/
def Hom.onUnits {B C : Type*} [MonoidWithZero B] [MonoidWithZero C]
    [NullRelation B] [NullRelation C] (f : Hom B C) : Bˣ →* Cˣ :=
  Units.map f.toMonoidWithZeroHom.toMonoidHom

@[simp] theorem Hom.onUnits_sign (f : Hom F G) : f.onUnits (signUnit F) = signUnit G :=
  Units.ext f.map_epsilon

end Coefficients

namespace PluckerBand.Realization
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i j : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)

local notation "A" => UniversalIdyll hE hi

/-- Ordered basis coordinate in the chart with pivot i. -/
def basisUnit (hj : j ∈ bases M) : Aˣ :=
  ((homEquiv i (bases M) (Hom.id A)).val.property j hj).unit

theorem basisUnit_val (hj : j ∈ bases M) :
    (basisUnit hE hi hj).val = coordinate i (bases M) j :=
  IsUnit.unit_spec _

@[simp] theorem basisUnit_self : basisUnit hE hi hi = 1 := by
  apply Units.ext
  rw [basisUnit_val]
  exact (homEquiv i (bases M) (Hom.id A)).chart.property

/-- Induct on units without assuming unique monomial representatives.
The denominators involve only basis coordinates. A nonzero numerator
may be signed but cannot contain a coordinate outside the support. -/
theorem universal_unit_induction {P : Aˣ → Prop} (u : Aˣ) (one : P 1)
    (sign : P (signUnit A)) (basis : ∀ j (hj : j ∈ bases M), P (basisUnit hE hi hj))
    (mul : ∀ {a b}, P a → P b → P (a * b)) (inv : ∀ {a}, P a → P a⁻¹) : P u := by
  let good := fun a : A ↦ a = 0 ∨ ∃ v : Aˣ, v.val = a ∧ P v
  have ho : good 1 := .inr ⟨1,rfl,one⟩
  have hm {a b : A} (ha : good a) (hb : good b) : good (a * b) := by
    rcases ha with rfl | ⟨v,rfl,hv⟩
    · exact .inl (zero_mul _)
    rcases hb with rfl | ⟨w,rfl,hw⟩
    · exact .inl (mul_zero _)
    exact .inr ⟨v*w,rfl,mul hv hw⟩
  have hc (j) : good (coordinate i (bases M) j) := by
    by_cases hj : j ∈ bases M
    · exact .inr ⟨_,basisUnit_val hE hi hj,basis j hj⟩
    exact .inl ((homEquiv i (bases M) (Hom.id A)).property j hj)
  obtain ⟨d,hd,hu,m,he⟩ := signed_fraction i (bases M) u.val
  have hdg : good d := by
    refine Submonoid.closure_induction (motive := fun a _ ↦ good a) ?_ ho
      (fun _ _ _ _ ↦ hm) hd
    rintro _ ⟨j,_,rfl⟩
    exact hc j
  change A at d
  change IsUnit (M := A) d at hu
  change u.val * d = _ at he
  have hn : good (u.val * d) := by
    rw [he]
    let z : (Fin M.eRank.toNat → E) → A := coordinate i (bases M)
    let f := FreeBand.evaluate z
    refine FreeBand.induction_on (P := fun a ↦ good (f a)) m
      (.inl f.map_zero) (f.map_one.symm ▸ ho) ?_ ?_ ?_
    · rw [FreeBand.hom_epsilon]
      exact .inr ⟨_,(Tract.eq_epsilon (Band.null_pair 1)).symm,sign⟩
    · intro j
      unfold f
      rw [FreeBand.evaluate_generator z]
      exact hc j
    · intro x y hx hy
      rw [f.map_mul]
      exact hm hx hy
  obtain ⟨v,hv,hpv⟩ := hdg.resolve_left hu.ne_zero
  obtain ⟨w,hw,hpw⟩ := hn.resolve_left (mul_ne_zero u.ne_zero hu.ne_zero)
  have h : w = u * v := Units.ext (by rw [hw,Units.val_mul,hv])
  rw [h] at hpw
  simpa using mul hpw (inv hpv)

variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] [Band F]

/-- A common scalar is forced by the normalization at the pivot. -/
theorem basisUnit_rescale {f g : Hom A F} {t : E → Fˣ}
    (h : t • (classify hE hi f).val = (classify hE hi g).val) (hj : j ∈ bases M) :
    g.onUnits (basisUnit hE hi hj) =
      labelProduct t (Set.range j) / labelProduct t (Set.range i) * f.onUnits (basisUnit hE hi hj) := by
  obtain ⟨u,hu⟩ := Quotient.exact h
  have he {x} (hx : x ∈ bases M) :
      labelProduct t (Set.range x) * f.onUnits (basisUnit hE hi hx) =
        u * g.onUnits (basisUnit hE hi hx) := by
    rw [labelProduct_range t (KrasnerRecovery.injective_of_base_range M hx)]
    apply Units.ext
    rw [Units.val_mul,Units.val_mul]
    have hv (a : Hom A F) : (a.onUnits (basisUnit hE hi hx)).val =
        a.toMonoidWithZeroHom (coordinate i (bases M) x) :=
      congrArg a.toMonoidWithZeroHom (basisUnit_val hE hi hx)
    rw [hv,hv]
    exact congrArg (fun p : PluckerCoordinates F E M.eRank.toNat ↦ p x) hu
  have hi' := he hi
  rw [basisUnit_self,map_one,map_one,mul_one,mul_one] at hi'
  apply mul_left_cancel (a := u)
  rw [← he hj,← hi',← mul_assoc,mul_div_cancel]

end PluckerBand.Realization
end Applications.Matroid
