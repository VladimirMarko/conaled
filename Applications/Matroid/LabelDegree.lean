import Applications.Matroid.UniversalUnits
import Applications.Matroid.TropicalKrasner

/-! # Label degree of universal units via tropical integer evaluations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand.Realization
open Coefficients Set
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i j : Fin M.eRank.toNat → E} (hE : M.E = univ) (hi : i ∈ bases M)
  {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] [Band F]

local notation "A" => UniversalIdyll hE hi

/-- Rescale the classified representation and restore the pivot value to one. -/
def rescaled (f : Hom A F) (t : E → Fˣ) : Hom A F :=
  (classify hE hi).symm ⟨t • (classify hE hi f).val,by
    rw [StrongCoefficientMatroid.native_smul]; exact (classify hE hi f).property⟩

theorem classify_rescaled (f : Hom A F) (t : E → Fˣ) :
    (classify hE hi (rescaled hE hi f t)).val = t • (classify hE hi f).val := by
  rw [rescaled,Equiv.apply_symm_apply]

abbrev DegreeTarget := TropicalValue (WithZero (Multiplicative ℤ))

def exponent : DegreeTargetˣ ≃* Multiplicative ℤ := WithZero.unitsWithZeroEquiv

def trivialPoint : Hom A DegreeTarget :=
  (Krasner.tropical _).comp (Krasner.support A)

/-- Give exactly one label tropical exponent one. -/
def probe (e x : E) : DegreeTargetˣ := by
  classical
  exact exponent.symm (if x = e then Multiplicative.ofAdd 1 else 1)

private theorem probe_product (e : E) (S : Set E) [Decidable (e ∈ S)] :
    exponent (labelProduct (probe e) S) =
      (if e ∈ S then Multiplicative.ofAdd (1 : ℤ) else 1) := by
  classical
  simp [labelProduct,map_prod,probe]

/-- The multiplicative notation on the target writes addition of degrees
as multiplication. A single evaluation in the Krasner target alone would
lose every exponent. -/
def labelDegree : Aˣ →* (E → Multiplicative ℤ) :=
  MonoidHom.pi fun e ↦ exponent.toMonoidHom.comp
    ((rescaled hE hi (trivialPoint hE hi) (probe e)).onUnits /
      (trivialPoint hE hi).onUnits)

theorem labelDegree_apply (u : Aˣ) (e : E) :
    labelDegree hE hi u e = exponent
      ((rescaled hE hi (trivialPoint hE hi) (probe e)).onUnits u /
        (trivialPoint hE hi).onUnits u) := rfl

@[simp] theorem labelDegree_sign : labelDegree hE hi (signUnit A) = 1 := by
  funext e
  simp [labelDegree_apply]

theorem labelDegree_basis (hj : j ∈ bases M) (e : E) :
    (labelDegree hE hi (basisUnit hE hi hj) e).toAdd =
      (range j).indicator (fun _ ↦ (1 : ℤ)) e - (range i).indicator (fun _ ↦ (1 : ℤ)) e := by
  classical
  have h := basisUnit_rescale hE hi (classify_rescaled hE hi (trivialPoint hE hi) (probe e)).symm hj
  rw [labelDegree_apply,h,mul_div_cancel_right,map_div,probe_product,probe_product]
  simp [Set.indicator,apply_ite Multiplicative.toAdd]

variable {G : Type*} [CommGroup G]

/-- Evaluate a formal label degree on a family of commuting units. -/
def character (t : E → G) : (E → Multiplicative ℤ) →* G where
  toFun d := labelProduct (fun e ↦ t e ^ (d e).toAdd) univ
  map_one' := by simp [labelProduct]
  map_mul' a b := by simp [labelProduct,zpow_add,Finset.prod_mul_distrib]

private theorem product_indicator (t : E → G) (S : Set E) :
    labelProduct (fun e ↦ t e ^ (S.indicator (fun _ ↦ (1 : ℤ)) e)) univ =
      labelProduct t S := by
  classical
  have he : (toFinite (univ : Set E)).toFinset.filter (· ∈ S) = (toFinite S).toFinset := by
    ext; simp
  rw [labelProduct,labelProduct,← he,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro e _
  by_cases h : e ∈ S <;> simp [h]

theorem character_basis (hj : j ∈ bases M) (t : E → G) :
    character t (labelDegree hE hi (basisUnit hE hi hj)) =
      labelProduct t (range j) / labelProduct t (range i) := by
  change labelProduct _ univ = _
  conv_rhs => rw [← product_indicator,← product_indicator t (range i)]
  simp only [labelProduct,labelDegree_basis,zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]

/-- Every specialization of a unit transforms by its label character. -/
theorem degree_rescale {f g : Hom A F} {t : E → Fˣ}
    (h : t • (classify hE hi f).val = (classify hE hi g).val) (u : Aˣ) :
    g.onUnits u = character t (labelDegree hE hi u) * f.onUnits u := by
  induction u using universal_unit_induction hE hi with
  | one => simp
  | sign => simp
  | basis j hj => rw [character_basis]; exact basisUnit_rescale hE hi h hj
  | mul ha hb => rw [map_mul,map_mul,map_mul,map_mul,ha,hb,mul_mul_mul_comm]
  | inv ha => rw [map_inv,map_inv,map_inv,map_inv,ha,mul_inv]

end Applications.Matroid.PluckerBand.Realization
