import Applications.Matroid.FieldOrder
import Applications.Matroid.FourPointTract
import Applications.Matroid.Krasner

/-! # The three sign orbits of four labelled points -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients

variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

theorem support_comp (f : Hom F G) : (Krasner.support G).comp f = Krasner.support F := by
  ext x
  by_cases hx : x = 0
  · rw [hx, Hom.map_zero, Hom.map_zero]
  · exact (Krasner.eq_one_of_ne_zero (mt (Hom.map_eq_zero_iff _ x).mp hx)).trans
      (Krasner.eq_one_of_ne_zero (mt (Hom.map_eq_zero_iff _ x).mp hx)).symm

namespace FourPoint

/-- Change coefficients on the uniform orbit space. -/
def mapStrong (f : Hom F G) (o : StrongOrbits F) : StrongOrbits G :=
  strongPairEquiv.symm (NullPair.map f (strongPairEquiv o))

theorem mapStrong_apply (f : Hom F G) {P : StrongCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) :
    mapStrong f (strongOrbit h) = strongOrbit (P := StrongCoefficientMatroid.map f P)
      (by rwa [StrongCoefficientMatroid.native_map]) := by
  apply strongPairEquiv.injective
  rw [mapStrong, Equiv.apply_symm_apply, strongPairEquiv_map]

@[simp] theorem mapStrong_id (o : StrongOrbits F) : mapStrong (Hom.id F) o = o := by
  apply strongPairEquiv.injective
  rw [mapStrong, Equiv.apply_symm_apply]
  rfl

theorem mapStrong_comp {H : Type*} [CommGroupWithZero H] [NullRelation H] [Tract H]
    (g : Hom G H) (f : Hom F G) (o : StrongOrbits F) :
    mapStrong (g.comp f) o = mapStrong g (mapStrong f o) := by
  simp only [mapStrong, Equiv.apply_symm_apply]
  rfl

/-- Transport the same action across the proved weak/strong equivalence. -/
def mapWeak (f : Hom F G) (o : WeakOrbits F) : WeakOrbits G :=
  forget (mapStrong f (forget.symm o))

theorem mapWeak_apply (f : Hom F G) {P : WeakCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) :
    mapWeak f (weakOrbit h) = weakOrbit (P := WeakCoefficientMatroid.map f P)
      (by rwa [WeakCoefficientMatroid.native_map]) := by
  apply weakPairEquiv.injective
  simp only [mapWeak, forget, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, mapStrong]
  exact (weakPairEquiv_map f h).symm

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open SignTract

/-- Read the signs after coefficient change, using the field parameter as input. -/
def signs (x : Parameter K) : NullPair SignType :=
  strongPairEquiv (mapStrong (signMap K) (strongEquiv.symm x))

theorem signs_val (x : Parameter K) :
    (signs x).val = (SignType.sign x.val, SignType.sign (1 - x.val)) := by
  rw [signs, mapStrong, Equiv.apply_symm_apply]
  change (signMap K (strongPairEquiv (strongEquiv.symm x)).val.1,
    signMap K (strongPairEquiv (strongEquiv.symm x)).val.2) = _
  rw [strongPairEquiv_field, Equiv.apply_symm_apply, signMap_apply, signMap_apply]

theorem weak_signs (o : WeakOrbits K) :
    weakPairEquiv (mapWeak (signMap K) o) = signs (weakEquiv o) := by
  apply Subtype.ext
  rw [signs_val]
  simp only [mapWeak, forget, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply, mapStrong]
  change (signMap K (weakPairEquiv o).val.1, signMap K (weakPairEquiv o).val.2) = _
  rw [weakPairEquiv_field, signMap_apply, signMap_apply]

theorem signs_left (x : Parameter K) : (signs x).val = (-1,1) ↔ x.val < 0 := by
  rw [signs_val, Prod.mk.injEq, sign_eq_neg_one_iff, sign_eq_one_iff, sub_pos]
  exact and_iff_left_of_imp fun h ↦ h.trans zero_lt_one

theorem signs_middle (x : Parameter K) :
    (signs x).val = (1,1) ↔ 0 < x.val ∧ x.val < 1 := by
  rw [signs_val, Prod.mk.injEq, sign_eq_one_iff, sign_eq_one_iff, sub_pos]

theorem signs_right (x : Parameter K) : (signs x).val = (1,-1) ↔ 1 < x.val := by
  rw [signs_val, Prod.mk.injEq, sign_eq_one_iff, sign_eq_neg_one_iff, sub_neg]
  exact and_iff_right_of_imp fun h ↦ zero_lt_one.trans h

theorem sign_cases (z : NullPair SignType) :
    z.val = (-1,1) ∨ z.val = (1,1) ∨ z.val = (1,-1) := by
  rcases z with ⟨⟨a,b⟩, ha, hb, h⟩
  change (a,b) = (-1,1) ∨ (a,b) = (1,1) ∨ (a,b) = (1,-1)
  revert ha hb h
  cases a <;> cases b <;> simp [null_iff, epsilon]

theorem signs_surjective : Function.Surjective (signs (K := K)) := by
  intro z
  rcases sign_cases z with hz | hz | hz
  · refine ⟨⟨-1, neg_one_lt_zero.ne, (neg_one_lt_zero.trans zero_lt_one).ne⟩, Subtype.ext ?_⟩
    rw [hz, signs_left]
    exact neg_one_lt_zero
  · obtain ⟨x, hx, h⟩ := exists_between (zero_lt_one : (0 : K) < 1)
    refine ⟨⟨x, hx.ne', h.ne⟩, Subtype.ext ?_⟩
    rw [hz, signs_middle]
    exact ⟨hx,h⟩
  · obtain ⟨x, h⟩ := exists_gt (1 : K)
    refine ⟨⟨x, (zero_lt_one.trans h).ne', h.ne'⟩, Subtype.ext ?_⟩
    rw [hz, signs_right]
    exact h

theorem signMap_surjective : Function.Surjective (mapStrong (signMap K)) := by
  intro o
  obtain ⟨x, hx⟩ := signs_surjective (K := K) (strongPairEquiv o)
  exact ⟨strongEquiv.symm x, strongPairEquiv.injective hx⟩

theorem signMap_weak_surjective : Function.Surjective (mapWeak (signMap K)) := by
  intro o
  obtain ⟨p,hp⟩ := signMap_surjective (K := K) (forget.symm o)
  exact ⟨forget p, by rw [mapWeak, Equiv.symm_apply_apply, hp, Equiv.apply_symm_apply]⟩

end FourPoint
end Applications.Matroid
