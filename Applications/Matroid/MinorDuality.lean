import Applications.Matroid.StrongMinors

/-! # Signed projective duality exchanges deletion and contraction -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients PluckerCoordinates SignedComplement
open scoped _root_.Matroid
variable {E F : Type*} [Fintype E] [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r s : ℕ} {e : E}

theorem card_remaining (e : E) [Fintype (remaining e)] :
    Fintype.card (remaining e) + 1 = Fintype.card E := by
  classical
  exact Fintype.card_option.symm.trans (Fintype.card_congr (Equiv.optionSubtypeNe e))

namespace WeakCoefficientMatroid

/-- Specify the complementary rank by its sum with the input rank. -/
def dualAt (P : WeakCoefficientMatroid F E r) (h : Fintype.card E = r + s) :
    WeakCoefficientMatroid F E s :=
  castRank (by omega) P.dual

theorem native_dualAt (P : WeakCoefficientMatroid F E r) (h : Fintype.card E = r + s) :
    (P.dualAt h).native = P.native✶ := by
  have he : Fintype.card E - r = s := by omega
  subst s
  exact P.native_dual

theorem dualAt_twice (P : WeakCoefficientMatroid F E r) (h : Fintype.card E = r + s) :
    (P.dualAt h).dualAt (show Fintype.card E = s + r by omega) = P := by
  have he : Fintype.card E - r = s := by omega
  subst s
  exact P.dual_dual

variable [Fintype (remaining e)]

theorem dual_contract (P : WeakCoefficientMatroid F E (r+1)) (he : P.native.IsNonloop e)
    (h : Fintype.card E = r+1+s) :
    (P.contract e he).dualAt (show Fintype.card (remaining e) = r+s by
      have := card_remaining e
      omega) = (P.dualAt h).delete e (by
        rw [native_dualAt,_root_.Matroid.dual_isColoop_iff_isLoop]
        exact he.not_isLoop) := by
  let a : (Fin r ⊕ Fin s) ≃ remaining e := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    have := card_remaining e
    omega)
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  simp only [dualAt,contract_mk,castRank_dual_mk _ _ _ a,
    castRank_dual_mk _ _ _ (extendOrder e a),delete_mk,signedComplement_insertAt]

theorem dual_delete (P : WeakCoefficientMatroid F E r) (he : ¬ P.native.IsColoop e)
    (h : Fintype.card E = r+(s+1)) :
    (P.delete e he).dualAt (show Fintype.card (remaining e) = r+s by
      have := card_remaining e
      omega) = (P.dualAt h).contract e (by
        rw [native_dualAt,← _root_.Matroid.not_isLoop_iff (by simp),
          _root_.Matroid.dual_isLoop_iff_isColoop]
        exact he) := by
  have hd : (P.dualAt h).native.IsNonloop e := by
    rw [native_dualAt,← _root_.Matroid.not_isLoop_iff (by simp),
      _root_.Matroid.dual_isLoop_iff_isColoop]
    exact he
  have ha := dual_contract _ hd (show Fintype.card E = s+1+r by omega)
  simp only [dualAt_twice] at ha
  rw [← ha,dualAt_twice]

end WeakCoefficientMatroid

namespace StrongCoefficientMatroid

/-- Specify the complementary rank by its sum with the input rank. -/
def dualAt (P : StrongCoefficientMatroid F E r) (h : Fintype.card E = r + s) :
    StrongCoefficientMatroid F E s :=
  castRank (by omega) P.dual

@[simp] theorem toWeak_dualAt (P : StrongCoefficientMatroid F E r) (h : Fintype.card E = r + s) :
    (P.dualAt h).toWeak = P.toWeak.dualAt h := by
  rw [dualAt,toWeak_castRank,toWeak_dual]
  rfl

theorem native_dualAt (P : StrongCoefficientMatroid F E r) (h : Fintype.card E = r + s) :
    (P.dualAt h).native = P.native✶ := by
  rw [← native_toWeak,toWeak_dualAt,WeakCoefficientMatroid.native_dualAt,native_toWeak]

theorem dualAt_twice (P : StrongCoefficientMatroid F E r) (h : Fintype.card E = r + s) :
    (P.dualAt h).dualAt (show Fintype.card E = s + r by omega) = P := by
  apply toWeak_injective
  rw [toWeak_dualAt,toWeak_dualAt,WeakCoefficientMatroid.dualAt_twice]

variable [Fintype (remaining e)]

theorem dual_contract (P : StrongCoefficientMatroid F E (r+1)) (he : P.native.IsNonloop e)
    (h : Fintype.card E = r+1+s) :
    (P.contract e he).dualAt (show Fintype.card (remaining e) = r+s by
      have := card_remaining e
      omega) = (P.dualAt h).delete e (by
        rw [native_dualAt,_root_.Matroid.dual_isColoop_iff_isLoop]
        exact he.not_isLoop) := by
  apply toWeak_injective
  simp only [toWeak_dualAt,toWeak_contract,toWeak_delete]
  exact WeakCoefficientMatroid.dual_contract P.toWeak (by rwa [native_toWeak]) h

theorem dual_delete (P : StrongCoefficientMatroid F E r) (he : ¬ P.native.IsColoop e)
    (h : Fintype.card E = r+(s+1)) :
    (P.delete e he).dualAt (show Fintype.card (remaining e) = r+s by
      have := card_remaining e
      omega) = (P.dualAt h).contract e (by
        rw [native_dualAt,← _root_.Matroid.not_isLoop_iff (by simp),
          _root_.Matroid.dual_isLoop_iff_isColoop]
        exact he) := by
  apply toWeak_injective
  simp only [toWeak_dualAt,toWeak_contract,toWeak_delete]
  exact WeakCoefficientMatroid.dual_delete P.toWeak (by rwa [native_toWeak]) h

end StrongCoefficientMatroid
end Applications.Matroid
