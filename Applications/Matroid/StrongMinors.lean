import Applications.Matroid.WeakMinors

/-! # Rank-preserving deletion and rank-lowering contraction on strong projective points -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients PluckerCoordinates
open scoped _root_.Matroid
variable {E F G : Type*} [Finite E] [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] {r : ℕ} {e : E}

namespace StrongCoefficientMatroid

omit [Finite E] in
theorem exists_mk (P : StrongCoefficientMatroid F E r) :
    ∃ (p : PluckerCoordinates F E r) (hp : p.Strong), mk p hp = P :=
  ⟨_,_,Quotient.out_eq P⟩

private theorem exists_delete (P : StrongCoefficientMatroid F E r) (e : E) (h : ¬ P.native.IsColoop e) :
    ∃ Q : StrongCoefficientMatroid F (remaining e) r,
      Q.toWeak = P.toWeak.delete e (by rwa [native_toWeak]) := by
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  simp only [toWeak_mk,WeakCoefficientMatroid.delete_mk]
  exact ⟨mk _ (hp.restrictTo ((spans_remaining_iff hp.weak).mpr h)),rfl⟩

def delete (P : StrongCoefficientMatroid F E r) (e : E) (h : ¬ P.native.IsColoop e) :
    StrongCoefficientMatroid F (remaining e) r :=
  (exists_delete P e h).choose

@[simp] theorem toWeak_delete (P : StrongCoefficientMatroid F E r) (h : ¬ P.native.IsColoop e) :
    (P.delete e h).toWeak = P.toWeak.delete e (by rwa [native_toWeak]) :=
  (exists_delete P e h).choose_spec

theorem delete_mk (p : PluckerCoordinates F E r) (hp : p.Strong)
    (h : ¬ (mk p hp).native.IsColoop e) :
    (mk p hp).delete e h = mk (p.restrictTo _ ((spans_remaining_iff hp.weak).mpr h))
      (hp.restrictTo _) := by
  apply toWeak_injective
  simp only [toWeak_delete,toWeak_mk,WeakCoefficientMatroid.delete_mk]

private theorem exists_contract (P : StrongCoefficientMatroid F E (r+1)) (e : E) (h : P.native.IsNonloop e) :
    ∃ Q : StrongCoefficientMatroid F (remaining e) r,
      Q.toWeak = P.toWeak.contract e (by rwa [native_toWeak]) := by
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  simp only [toWeak_mk,WeakCoefficientMatroid.contract_mk]
  exact ⟨mk _ (hp.insertAt ((occurs_iff hp.weak).mpr h)),rfl⟩

def contract (P : StrongCoefficientMatroid F E (r+1)) (e : E) (h : P.native.IsNonloop e) :
    StrongCoefficientMatroid F (remaining e) r :=
  (exists_contract P e h).choose

@[simp] theorem toWeak_contract (P : StrongCoefficientMatroid F E (r+1)) (h : P.native.IsNonloop e) :
    (P.contract e h).toWeak = P.toWeak.contract e (by rwa [native_toWeak]) :=
  (exists_contract P e h).choose_spec

theorem contract_mk (p : PluckerCoordinates F E (r+1)) (hp : p.Strong)
    (h : (mk p hp).native.IsNonloop e) :
    (mk p hp).contract e h = mk (p.insertAt e ((occurs_iff hp.weak).mpr h))
      (hp.insertAt _) := by
  apply toWeak_injective
  simp only [toWeak_contract,toWeak_mk,WeakCoefficientMatroid.contract_mk]

theorem native_delete (P : StrongCoefficientMatroid F E r) (h : ¬ P.native.IsColoop e) :
    (P.delete e h).native = onRemaining e (P.native ＼ {e}) := by
  rw [← native_toWeak,toWeak_delete,WeakCoefficientMatroid.native_delete,native_toWeak]

theorem native_contract (P : StrongCoefficientMatroid F E (r+1)) (h : P.native.IsNonloop e) :
    (P.contract e h).native = onRemaining e (P.native ／ {e}) := by
  rw [← native_toWeak,toWeak_contract,WeakCoefficientMatroid.native_contract,native_toWeak]

theorem map_delete (f : Hom F G) (P : StrongCoefficientMatroid F E r) (h : ¬ P.native.IsColoop e) :
    map f (P.delete e h) = (map f P).delete e (by rwa [native_map]) := by
  apply toWeak_injective
  simp only [toWeak_map,toWeak_delete,WeakCoefficientMatroid.map_delete]

theorem map_contract (f : Hom F G) (P : StrongCoefficientMatroid F E (r+1))
    (h : P.native.IsNonloop e) :
    map f (P.contract e h) = (map f P).contract e (by rwa [native_map]) := by
  apply toWeak_injective
  simp only [toWeak_map,toWeak_contract,WeakCoefficientMatroid.map_contract]

theorem delete_smul (t : E → Fˣ) (P : StrongCoefficientMatroid F E r) (h : ¬ P.native.IsColoop e) :
    (t • P).delete e (by rwa [native_smul]) = (fun x : remaining e ↦ t x) • P.delete e h := by
  apply toWeak_injective
  simp only [toWeak_smul,toWeak_delete]
  exact WeakCoefficientMatroid.delete_smul t P.toWeak (by rwa [native_toWeak])

theorem contract_smul (t : E → Fˣ) (P : StrongCoefficientMatroid F E (r+1))
    (h : P.native.IsNonloop e) :
    (t • P).contract e (by rwa [native_smul]) = (fun x : remaining e ↦ t x) • P.contract e h := by
  apply toWeak_injective
  simp only [toWeak_smul,toWeak_contract]
  exact WeakCoefficientMatroid.contract_smul t P.toWeak (by rwa [native_toWeak])

end StrongCoefficientMatroid
end Applications.Matroid
