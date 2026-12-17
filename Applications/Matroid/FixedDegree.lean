import Applications.Matroid.LabelDegree
import Applications.Matroid.StrongFoundation

/-! # The fixed units are the kernel of label degree -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.StrongFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)
  {F : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]

local notation "A" => UniversalIdyll hE hi
local notation "ρ" => endomorphism hE hi c

/-- Degree zero gives invariance over every target, in any universe. -/
theorem invariant_of_degree {u : Aˣ} (hd : labelDegree hE hi u = 1)
    (f : Hom A F) (t : E → Fˣ) : (rescaled hE hi f t).onUnits u = f.onUnits u := by
  rw [degree_rescale hE hi (classify_rescaled hE hi f t).symm,hd,map_one,one_mul]

/-- A single tropical integer point with one rescaling per label detects
all degrees. The identity of the degree group represents zero exponents. -/
theorem degree_iff_probes (u : Aˣ) :
    labelDegree hE hi u = 1 ↔ ∀ e,
      (rescaled hE hi (trivialPoint hE hi) (probe e)).onUnits u =
        (trivialPoint hE hi).onUnits u := by
  refine ⟨fun hd _ ↦ invariant_of_degree hE hi hd _ _,fun h ↦ ?_⟩
  funext e
  rw [labelDegree_apply,h,div_self',map_one]
  rfl

/-- Even restricting the converse test to small targets suffices,
since that class already includes the tropical integer probes. -/
theorem degree_iff_invariant (u : Aˣ) :
    labelDegree hE hi u = 1 ↔
      ∀ (K : Type) [CommGroupWithZero K] [NullRelation K] [Band K] [Tract K]
        (f : Hom A K) (t : E → Kˣ), (rescaled hE hi f t).onUnits u = f.onUnits u :=
  ⟨fun h _ _ _ _ _ ↦ invariant_of_degree hE hi h,
    fun h ↦ (degree_iff_probes hE hi u).mpr fun e ↦ h _ _ (probe e)⟩

theorem fixed_iff_degree (u : Aˣ) : (ρ).onUnits u = u ↔ labelDegree hE hi u = 1 := by
  constructor
  · intro h
    apply (degree_iff_probes hE hi u).mpr
    intro e
    let f := trivialPoint hE hi
    let g := rescaled hE hi f (probe e)
    have hr : g.comp (inclusion hE hi c) = f.comp (inclusion hE hi c) :=
      (restrict_eq_iff hE hi c g f).mpr ⟨_,(classify_rescaled hE hi f (probe e)).symm⟩
    change g.onUnits u = f.onUnits u
    rw [← h]
    exact congrArg (fun k ↦ Hom.onUnits k ((project hE hi c).onUnits u)) hr
  intro hd
  obtain ⟨t,ht⟩ := (restrict_eq_iff hE hi c ρ (Hom.id A)).mp (by
    rw [Hom.id_comp]
    exact Hom.ext fun a ↦ a.fixed)
  rw [degree_rescale hE hi ht,hd,map_one,one_mul]
  rfl

/-- The inclusion of the foundation identifies its units with the
degree kernel, independently of the exchange paths used. -/
theorem units_range : (inclusion hE hi c).onUnits.range = (labelDegree hE hi).ker := by
  ext u
  rw [MonoidHom.mem_ker,← fixed_iff_degree hE hi c]
  constructor
  · rintro ⟨v,rfl⟩
    exact Units.ext v.val.fixed
  exact fun h ↦ ⟨(project hE hi c).onUnits u,h⟩

end Applications.Matroid.StrongFoundation
