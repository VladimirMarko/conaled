import Applications.Matroid.MinorSupport

/-! # Rank-preserving deletion and rank-lowering contraction on weak projective points -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients PluckerCoordinates
open scoped _root_.Matroid
variable {E F G : Type*} [Finite E] [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G] {r : ℕ} {e : E}

namespace WeakCoefficientMatroid

def delete (P : WeakCoefficientMatroid F E r) (e : E) (h : ¬ P.native.IsColoop e) :
    WeakCoefficientMatroid F (remaining e) r :=
  let hp := P.out.property
  let hs := (spans_remaining_iff (e := e) hp).mpr (by
    rw [← native_mk,show mk P.out.val hp = P from Quotient.out_eq P]
    exact h)
  mk (P.out.val.restrictTo _ hs) (hp.restrictTo hs)

def contract (P : WeakCoefficientMatroid F E (r+1)) (e : E) (h : P.native.IsNonloop e) :
    WeakCoefficientMatroid F (remaining e) r :=
  let hp := P.out.property
  let ho := (occurs_iff (e := e) hp).mpr (by
    rw [← native_mk,show mk P.out.val hp = P from Quotient.out_eq P]
    exact h)
  mk (P.out.val.insertAt _ ho) (hp.insertAt ho)

theorem delete_mk (p : PluckerCoordinates F E r) (hp : p.Weak)
    (h : ¬ (mk p hp).native.IsColoop e) :
    (mk p hp).delete e h = mk (p.restrictTo _ ((spans_remaining_iff hp).mpr h))
      (hp.restrictTo _) := by
  obtain ⟨u,hu⟩ := mk_eq_mk.mp (show mk (mk p hp).out.val (mk p hp).out.property =
    mk p hp from Quotient.out_eq _)
  apply mk_eq_mk.mpr
  refine ⟨u,?_⟩
  ext x
  rw [restrictTo_apply,hu]
  rfl

theorem contract_mk (p : PluckerCoordinates F E (r+1)) (hp : p.Weak)
    (h : (mk p hp).native.IsNonloop e) :
    (mk p hp).contract e h = mk (p.insertAt e ((occurs_iff hp).mpr h))
      (hp.insertAt _) := by
  obtain ⟨u,hu⟩ := mk_eq_mk.mp (show mk (mk p hp).out.val (mk p hp).out.property =
    mk p hp from Quotient.out_eq _)
  apply mk_eq_mk.mpr
  refine ⟨u,?_⟩
  ext x
  rw [insertAt_apply,hu]
  rfl

omit [Finite E] in
theorem exists_mk (P : WeakCoefficientMatroid F E r) :
    ∃ (p : PluckerCoordinates F E r) (hp : p.Weak), mk p hp = P :=
  ⟨_,_,Quotient.out_eq P⟩

theorem native_delete (P : WeakCoefficientMatroid F E r) (h : ¬ P.native.IsColoop e) :
    (P.delete e h).native = onRemaining e (P.native ＼ {e}) := by
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  rw [delete_mk,native_mk,native_restrictTo,native_mk]

theorem native_contract (P : WeakCoefficientMatroid F E (r+1)) (h : P.native.IsNonloop e) :
    (P.contract e h).native = onRemaining e (P.native ／ {e}) := by
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  rw [contract_mk,native_mk,native_insertAt,native_mk]

theorem map_delete (f : Hom F G) (P : WeakCoefficientMatroid F E r) (h : ¬ P.native.IsColoop e) :
    map f (P.delete e h) = (map f P).delete e (by rwa [native_map]) := by
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  simp only [delete_mk,map_mk]
  rfl

theorem map_contract (f : Hom F G) (P : WeakCoefficientMatroid F E (r+1))
    (h : P.native.IsNonloop e) :
    map f (P.contract e h) = (map f P).contract e (by rwa [native_map]) := by
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  simp only [contract_mk,map_mk]
  rfl

theorem delete_smul (t : E → Fˣ) (P : WeakCoefficientMatroid F E r) (h : ¬ P.native.IsColoop e) :
    (t • P).delete e (by rwa [native_smul]) = (fun x : remaining e ↦ t x) • P.delete e h := by
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  simp only [smul_mk,delete_mk]
  rfl

/-- The factor at the removed label becomes one common scalar. -/
theorem contract_smul (t : E → Fˣ) (P : WeakCoefficientMatroid F E (r+1))
    (h : P.native.IsNonloop e) :
    (t • P).contract e (by rwa [native_smul]) = (fun x : remaining e ↦ t x) • P.contract e h := by
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  simp only [smul_mk,contract_mk,mk_eq_mk]
  refine ⟨t e,?_⟩
  ext x
  simp [Fin.prod_univ_succ,mul_assoc]

end WeakCoefficientMatroid
end Applications.Matroid
