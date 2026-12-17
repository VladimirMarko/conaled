import Applications.Matroid.CoefficientDescent
import Applications.Matroid.TractRatios

/-! # Descent of labelled rescaling classes by quadrangle ratios -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients ExchangeNormalization PluckerBand.Realization
variable {E F G : Type*} [Finite E] {M : _root_.Matroid E} {r : ℕ}
  [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]
  (L : BasisListing M r) (i : Hom F G)

namespace RescalingClasses

include L in
theorem map_injective (hi : Function.Injective i) :
    Function.Injective (map (M := M) (r := r) i) := by
  intro a b h
  apply toWeak_injective
  apply WeakRescalingClasses.map_injective L i hi
  rw [← toWeak_map,← toWeak_map,h]

theorem ratios_mem_range {a : RescalingClasses M r G} (h : a ∈ Set.range (map i))
    (Q : BasisQuadrangle M) : crossRatio L a Q ∈ i.onUnits.range := by
  obtain ⟨b,rfl⟩ := h
  exact ⟨_,(crossRatio_map L b Q i).symm⟩

end RescalingClasses

namespace StrongFoundation
variable {j : Fin M.eRank.toNat → E} (hE : M.E = Set.univ)
  (hj : j ∈ bases M) (c : Choice M M.eRank.toNat) (K : BasisListing M M.eRank.toNat)

/-- The sign lifts automatically. All remaining generators are observed
on quadrangles with six bases. -/
theorem restrict_range (f : Hom (UniversalIdyll hE hj) G)
    (h : ∀ Q : BasisQuadrangle M, Q.Nondegenerate →
      f.onUnits (quadrangleRatio hE hj K Q) ∈ i.onUnits.range) :
    ∀ x, f.comp (inclusion hE hj c) x ∈ Set.range i := by
  intro x
  by_cases hx : x = 0
  · exact ⟨0,by rw [hx,Hom.map_zero,Hom.map_zero]⟩
  have le : (inclusion hE hj c).onUnits.range ≤ i.onUnits.range.comap f.onUnits := by
    rw [generated_by_ratios hE hj K c,Subgroup.closure_le]
    rintro _ (rfl | ⟨Q,hQ,rfl⟩)
    · exact ⟨signUnit F,by simp⟩
    exact h Q hQ
  obtain ⟨v,hv⟩ := le (show (inclusion hE hj c).onUnits (Units.mk0 x hx) ∈
    (inclusion hE hj c).onUnits.range from ⟨_,rfl⟩)
  exact ⟨v.val,congrArg Units.val hv⟩

end StrongFoundation

namespace RescalingClasses
open StrongFoundation

/-- Over idylls with induced null relations the ratios characterize
the image, with no requirement on individual projective coordinates. -/
theorem mem_range_iff_ratios [Band F] [Band G] (hi : Function.Injective i)
    (hr : ∀ s : Multiset F, IsNull (s.map i) → IsNull s) (a : RescalingClasses M r G) :
    a ∈ Set.range (map i) ↔ ∀ Q : BasisQuadrangle M, Q.Nondegenerate →
      crossRatio L a Q ∈ i.onUnits.range := by
  refine ⟨fun h Q _ ↦ ratios_mem_range L i h Q,?_⟩
  induction a using Quotient.inductionOn with
  | _ P =>
    have hE : M.E = Set.univ := P.property ▸ P.val.native_ground
    have he := KrasnerRecovery.native_rank (StrongCoefficientMatroid.map (Krasner.support G) P.val)
    rw [StrongCoefficientMatroid.native_map,P.property] at he
    subst r
    obtain ⟨B,hB⟩ := M.exists_isBase
    have hj := listed L B hB
    obtain ⟨f,rfl⟩ := (classify hE hj).surjective P
    intro h
    let c := defaultChoice M
    have hm := restrict_range i hE hj c L f (fun Q hQ ↦ by
      rw [← crossRatio_classify hE hj L f Q]
      exact h Q hQ)
    obtain ⟨g,hg,_⟩ := Hom.factor_of_reflects i hi hr _ hm
    refine ⟨homEquiv hE hj c g,?_⟩
    rw [← StrongFoundation.homEquiv_natural,hg]
    exact StrongFoundation.restrict hE hj c f

end RescalingClasses
end Applications.Matroid
