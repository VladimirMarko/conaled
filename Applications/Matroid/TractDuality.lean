import Applications.Matroid.ComplementTransport
import Applications.Matroid.ComplementRelations

/-! # Projective duality for weak and strong matroids over tracts -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients PluckerCoordinates
variable {F G E D : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] {r s : ℕ}

namespace PluckerCoordinates
variable (p : PluckerCoordinates F E r) (a : (Fin r ⊕ Fin s) ≃ E)

/-- Every set-difference bound is reflected, including when the
complementary rank is smaller than the bound. -/
theorem signedComplement_bounded_iff (m : ℕ) :
    (p.signedComplement a).Bounded m ↔ p.Bounded m := by
  refine ⟨fun h => ?_, fun h => h.signedComplement a⟩
  simpa only [signedComplement_twice] using h.signedComplement ((Equiv.sumComm _ _).trans a)

theorem signedComplement_threeTerm_iff :
    (p.signedComplement a).ThreeTerm ↔ p.ThreeTerm := by
  rw [← bounded_three_iff, ← bounded_three_iff, signedComplement_bounded_iff]

theorem signedComplement_weak_iff :
    (p.signedComplement a).Weak ↔ p.Weak := by
  refine ⟨fun h => ?_, fun h => h.signedComplement a⟩
  simpa only [signedComplement_twice] using h.signedComplement ((Equiv.sumComm _ _).trans a)

theorem signedComplement_strong_iff :
    (p.signedComplement a).Strong ↔ p.Strong := by
  refine ⟨fun h => ?_, fun h => h.signedComplement a⟩
  simpa only [signedComplement_twice] using h.signedComplement ((Equiv.sumComm _ _).trans a)

theorem native_signedComplement [Finite E] (hp : p.Weak) :
    (p.signedComplement a).native (hp.signedComplement a) = (p.native hp)✶ := by
  apply _root_.Matroid.ext_isBase
  · simp
  intro B _
  rw [_root_.Matroid.dual_isBase_iff (by simp),PluckerCoordinates.native_ground,
    native_isBase,native_isBase,signedComplement_isBase,
    show (Set.univ : Set E) \ B = Bᶜ by ext; simp]
end PluckerCoordinates

variable [Fintype E] [Fintype D]

private def orderFor (p : PluckerCoordinates F E r) :
    (Fin r ⊕ Fin (Fintype.card E - r)) ≃ E :=
  Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le p.rank_le_card])

omit [Fintype E] in
private theorem congr_order {p q : PluckerCoordinates F E r} (h : p.ScalarEquivalent q)
    (a b : (Fin r ⊕ Fin s) ≃ E) :
    (p.signedComplement a).ScalarEquivalent (q.signedComplement b) := by
  obtain ⟨u,rfl⟩ := h
  rw [signedComplement_scale]
  exact ScalarEquivalent.trans ⟨u,rfl⟩ ⟨_,signedComplement_change q a b⟩

namespace WeakCoefficientMatroid

theorem rank_le_card (P : WeakCoefficientMatroid F E r) : r ≤ Fintype.card E := by
  induction P using Quotient.inductionOn with | _ p => exact p.val.rank_le_card

/-- Signed complementary coordinates modulo the reference sign. -/
def dual : WeakCoefficientMatroid F E r → WeakCoefficientMatroid F E (Fintype.card E - r) :=
  Quotient.map (fun p => ⟨p.val.signedComplement (orderFor p.val),
    p.property.signedComplement _⟩) (fun _ _ h => congr_order h _ _)

theorem castRank_dual_mk (p : PluckerCoordinates F E r) (hp : p.Weak)
    (h : Fintype.card E - r = s) (a : (Fin r ⊕ Fin s) ≃ E) :
    castRank h (mk p hp).dual = mk (p.signedComplement a) (hp.signedComplement a) := by
  subst s
  exact mk_eq_mk.mpr (congr_order (scalarEquivalent_refl p) (orderFor p) a)

theorem dual_dual (P : WeakCoefficientMatroid F E r) :
    castRank (Nat.sub_sub_self P.rank_le_card) P.dual.dual = P := by
  induction P using Quotient.inductionOn with
  | _ p =>
    let a := orderFor p.val
    change castRank _ (mk (p.val.signedComplement a) (p.property.signedComplement a)).dual = _
    rw [castRank_dual_mk _ _ _ ((Equiv.sumComm _ _).trans a)]
    apply mk_eq_mk.mpr
    rw [signedComplement_twice]
    exact scalarEquivalent_refl _

theorem dual_injective : Function.Injective (dual (F := F) (E := E) (r := r)) := by
  intro P Q h
  have he := congrArg (fun R => castRank (Nat.sub_sub_self P.rank_le_card) R.dual) h
  exact P.dual_dual.symm.trans (he.trans Q.dual_dual)

theorem native_dual (P : WeakCoefficientMatroid F E r) : P.dual.native = P.native✶ := by
  induction P using Quotient.inductionOn with
  | _ p =>
    change (p.val.signedComplement (orderFor p.val)).native
      (p.property.signedComplement _) = (p.val.native p.property)✶
    exact PluckerCoordinates.native_signedComplement _ _ _

theorem dual_map (f : Hom F G) (P : WeakCoefficientMatroid F E r) :
    (map f P).dual = map f P.dual := by
  induction P using Quotient.inductionOn with
  | _ p =>
    apply mk_eq_mk.mpr
    rw [← signedComplement_map]
    exact congr_order (scalarEquivalent_refl _) _ _

theorem dual_smul (t : E → Fˣ) (P : WeakCoefficientMatroid F E r) :
    (t • P).dual = t⁻¹ • P.dual := by
  induction P using Quotient.inductionOn with
  | _ p =>
    apply mk_eq_mk.mpr
    apply ScalarEquivalent.trans (congr_order (scalarEquivalent_refl _) _ (orderFor p.val))
    exact ⟨_, signedComplement_rescale _ _ _⟩

theorem dual_relabel (e : E ≃ D) (P : WeakCoefficientMatroid F E r) :
    castRank (congrArg (· - r) (Fintype.card_congr e).symm) (relabel e P).dual =
      relabel e P.dual := by
  induction P using Quotient.inductionOn with
  | _ p =>
    change castRank _ (mk (p.val.relabel e) (p.property.relabel e)).dual = _
    rw [castRank_dual_mk _ _ _ ((orderFor p.val).trans e)]
    apply mk_eq_mk.mpr
    rw [signedComplement_relabel]
    exact scalarEquivalent_refl _

end WeakCoefficientMatroid

namespace StrongCoefficientMatroid

theorem rank_le_card (P : StrongCoefficientMatroid F E r) : r ≤ Fintype.card E :=
  P.toWeak.rank_le_card

/-- Signed complementary coordinates with all Plücker relations. -/
def dual : StrongCoefficientMatroid F E r → StrongCoefficientMatroid F E (Fintype.card E - r) :=
  Quotient.map (fun p => ⟨p.val.signedComplement (orderFor p.val),
    p.property.signedComplement _⟩) (fun _ _ h => congr_order h _ _)

@[simp] theorem toWeak_dual (P : StrongCoefficientMatroid F E r) :
    P.dual.toWeak = P.toWeak.dual := by
  induction P using Quotient.inductionOn with | _ p => rfl

omit [Fintype E] in
@[simp] theorem toWeak_castRank (h : r = s) (P : StrongCoefficientMatroid F E r) :
    (castRank h P).toWeak = WeakCoefficientMatroid.castRank h P.toWeak := by
  subst s
  rfl

omit [Fintype E] [Fintype D] in
@[simp] theorem toWeak_relabel [Finite E] (e : E ≃ D) (P : StrongCoefficientMatroid F E r) :
    (relabel e P).toWeak = WeakCoefficientMatroid.relabel e P.toWeak := by
  induction P using Quotient.inductionOn with | _ p => rfl

theorem castRank_dual_mk (p : PluckerCoordinates F E r) (hp : p.Strong)
    (h : Fintype.card E - r = s) (a : (Fin r ⊕ Fin s) ≃ E) :
    castRank h (mk p hp).dual = mk (p.signedComplement a) (hp.signedComplement a) := by
  apply toWeak_injective
  rw [toWeak_castRank,toWeak_dual,toWeak_mk,toWeak_mk]
  exact WeakCoefficientMatroid.castRank_dual_mk _ _ _ _

theorem dual_dual (P : StrongCoefficientMatroid F E r) :
    castRank (Nat.sub_sub_self P.rank_le_card) P.dual.dual = P := by
  apply toWeak_injective
  rw [toWeak_castRank,toWeak_dual,toWeak_dual, WeakCoefficientMatroid.dual_dual]

theorem dual_injective : Function.Injective (dual (F := F) (E := E) (r := r)) := by
  intro P Q h
  have he := congrArg (fun R => castRank (Nat.sub_sub_self P.rank_le_card) R.dual) h
  exact P.dual_dual.symm.trans (he.trans Q.dual_dual)

theorem native_dual (P : StrongCoefficientMatroid F E r) : P.dual.native = P.native✶ := by
  rw [← native_toWeak,toWeak_dual,WeakCoefficientMatroid.native_dual,native_toWeak]

theorem dual_map (f : Hom F G) (P : StrongCoefficientMatroid F E r) :
    (map f P).dual = map f P.dual := by
  apply toWeak_injective
  rw [toWeak_dual,toWeak_map,toWeak_map,toWeak_dual,WeakCoefficientMatroid.dual_map]

theorem dual_smul (t : E → Fˣ) (P : StrongCoefficientMatroid F E r) :
    (t • P).dual = t⁻¹ • P.dual := by
  apply toWeak_injective
  rw [toWeak_dual,toWeak_smul,toWeak_smul,toWeak_dual,WeakCoefficientMatroid.dual_smul]

theorem dual_relabel (e : E ≃ D) (P : StrongCoefficientMatroid F E r) :
    castRank (congrArg (· - r) (Fintype.card_congr e).symm) (relabel e P).dual =
      relabel e P.dual := by
  apply toWeak_injective
  rw [toWeak_castRank,toWeak_dual,toWeak_relabel,toWeak_relabel,toWeak_dual,
    WeakCoefficientMatroid.dual_relabel]

end StrongCoefficientMatroid
end Applications.Matroid
