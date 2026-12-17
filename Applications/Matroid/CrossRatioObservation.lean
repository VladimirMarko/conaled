import Applications.Matroid.FoundationGenerators

/-! # Generalized cross ratios separate strong rescaling classes -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients ExchangeNormalization PluckerBand.Realization
variable {E F G : Type*} [Finite E] {M : _root_.Matroid E} {r : ℕ}
  [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

namespace RescalingClasses

/-- The order at each corner comes from L. -/
def crossRatio (L : BasisListing M r) (a : RescalingClasses M r F) (Q : BasisQuadrangle M) :=
  holonomy L a Q.loop

theorem crossRatio_map (L : BasisListing M r) (a : RescalingClasses M r F)
    (Q : BasisQuadrangle M) (f : Hom F G) :
    crossRatio L (map f a) Q = f.onUnits (crossRatio L a Q) :=
  holonomy_map L a Q.loop f

end RescalingClasses

namespace StrongFoundation
open RescalingClasses (ofRep)
variable {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (L : BasisListing M M.eRank.toNat) [Band F]

local notation "A" => UniversalIdyll hE hi

theorem crossRatio_classify (f : Hom A F) (Q : BasisQuadrangle M) :
    RescalingClasses.crossRatio L
      (ofRep (classify hE hi f).val (classify hE hi f).property) Q =
    f.onUnits (quadrangleRatio hE hi L Q) := by
  rw [ratio_loop]
  exact Q.loop.weight_map L (universal hE hi).val (universal hE hi).property f

/-- Agreement on nondegenerate ratios already suffices. The two maps
automatically agree on the universal sign. -/
theorem rescaling_iff_ratios (f g : Hom A F) :
    (∃ t : E → Fˣ, t • (classify hE hi g).val = (classify hE hi f).val) ↔
      ∀ Q : BasisQuadrangle M, Q.Nondegenerate →
        f.onUnits (quadrangleRatio hE hi L Q) = g.onUnits (quadrangleRatio hE hi L Q) := by
  constructor
  · intro h Q _
    rw [← crossRatio_classify,← crossRatio_classify,RescalingClasses.eq_iff.mpr h]
  intro h
  let c := defaultChoice M
  rw [← restrict_eq_iff hE hi c]
  apply Hom.ext
  intro a
  by_cases ha : a = 0
  · rw [ha,Hom.map_zero,Hom.map_zero]
  let v := Units.mk0 a ha
  let u := (inclusion hE hi c).onUnits v
  have hu : u ∈ Subgroup.closure (generators hE hi L) := by
    rw [← generated_by_ratios hE hi L c]
    exact ⟨v,rfl⟩
  suffices f.onUnits u = g.onUnits u from congrArg Units.val this
  refine Subgroup.closure_induction (p := fun x _ ↦ f.onUnits x = g.onUnits x)
    ?_ (by simp) ?_ ?_ hu
  · rintro _ (rfl | ⟨Q,hQ,rfl⟩)
    · simp
    exact h Q hQ
  · intro x y _ _ hx hy
    rw [map_mul,map_mul,hx,hy]
  intro x _ hx
  rw [map_inv,map_inv,hx]

end StrongFoundation

namespace RescalingClasses
variable [Band F]

/-- The observation itself does not require a pivot or exchange paths. -/
theorem eq_iff_ratios (L : BasisListing M r) (a b : RescalingClasses M r F) :
    a = b ↔ ∀ Q : BasisQuadrangle M, Q.Nondegenerate → crossRatio L a Q = crossRatio L b Q := by
  induction a using Quotient.inductionOn with
  | _ P =>
    induction b using Quotient.inductionOn with
    | _ R =>
      have hE : M.E = Set.univ := P.property ▸ P.val.native_ground
      have hr := KrasnerRecovery.native_rank (StrongCoefficientMatroid.map (Krasner.support F) P.val)
      rw [StrongCoefficientMatroid.native_map,P.property] at hr
      subst r
      obtain ⟨B,hB⟩ := M.exists_isBase
      have hi := listed L B hB
      obtain ⟨f,rfl⟩ := (classify hE hi).surjective P
      obtain ⟨g,rfl⟩ := (classify hE hi).surjective R
      change ofRep (classify hE hi f).val (classify hE hi f).property =
        ofRep (classify hE hi g).val (classify hE hi g).property ↔
        ∀ Q : BasisQuadrangle M, Q.Nondegenerate →
        crossRatio L (ofRep (classify hE hi f).val (classify hE hi f).property) Q =
        crossRatio L (ofRep (classify hE hi g).val (classify hE hi g).property) Q
      rw [eq_iff]
      simp only [StrongFoundation.crossRatio_classify hE hi L f,
        StrongFoundation.crossRatio_classify hE hi L g]
      exact StrongFoundation.rescaling_iff_ratios hE hi L f g

end RescalingClasses
end Applications.Matroid
