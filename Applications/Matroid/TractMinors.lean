import Applications.Matroid.MinorDuality

/-! # Single-label tract minors at loops and coloops

At a loop use rank-preserving deletion also for contraction. At a coloop
use rank-lowering contraction also for deletion. These abbreviations let
the same coefficient, weight and duality laws apply by reduction.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients PluckerCoordinates
open scoped _root_.Matroid
variable {E F : Type*} [Finite E] [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r : ℕ} {e : E}

namespace WeakCoefficientMatroid

theorem positive_of_nonloop (P : WeakCoefficientMatroid F E r) (h : P.native.IsNonloop e) :
    0 < r := by
  obtain ⟨p,hp,rfl⟩ := P.exists_mk
  obtain ⟨B,hb,he⟩ := h.exists_mem_isBase
  rw [native_mk,native_isBase] at hb
  obtain ⟨x,rfl,_⟩ := hb
  obtain ⟨i,_⟩ := he
  exact Nat.zero_lt_of_lt i.isLt

abbrev deleteColoop (P : WeakCoefficientMatroid F E (r+1)) (e : E) (h : P.native.IsColoop e) :=
  P.contract e h.isNonloop

abbrev contractLoop (P : WeakCoefficientMatroid F E r) (e : E) (h : P.native.IsLoop e) :=
  P.delete e h.not_isColoop

theorem native_deleteColoop (P : WeakCoefficientMatroid F E (r+1)) (h : P.native.IsColoop e) :
    (P.deleteColoop e h).native = onRemaining e (P.native ＼ {e}) := by
  rw [deleteColoop,native_contract,
    _root_.Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr h)]

theorem native_contractLoop (P : WeakCoefficientMatroid F E r) (h : P.native.IsLoop e) :
    (P.contractLoop e h).native = onRemaining e (P.native ／ {e}) := by
  rw [contractLoop,native_delete,
    _root_.Matroid.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr h)]

end WeakCoefficientMatroid

namespace StrongCoefficientMatroid

theorem positive_of_nonloop (P : StrongCoefficientMatroid F E r) (h : P.native.IsNonloop e) :
    0 < r :=
  P.toWeak.positive_of_nonloop (e := e) (by rwa [native_toWeak])

abbrev deleteColoop (P : StrongCoefficientMatroid F E (r+1)) (e : E) (h : P.native.IsColoop e) :=
  P.contract e h.isNonloop

abbrev contractLoop (P : StrongCoefficientMatroid F E r) (e : E) (h : P.native.IsLoop e) :=
  P.delete e h.not_isColoop

theorem native_deleteColoop (P : StrongCoefficientMatroid F E (r+1)) (h : P.native.IsColoop e) :
    (P.deleteColoop e h).native = onRemaining e (P.native ＼ {e}) := by
  rw [deleteColoop,native_contract,
    _root_.Matroid.contract_eq_delete_of_subset_coloops (Set.singleton_subset_iff.mpr h)]

theorem native_contractLoop (P : StrongCoefficientMatroid F E r) (h : P.native.IsLoop e) :
    (P.contractLoop e h).native = onRemaining e (P.native ／ {e}) := by
  rw [contractLoop,native_delete,
    _root_.Matroid.contract_eq_delete_of_subset_loops (Set.singleton_subset_iff.mpr h)]

end StrongCoefficientMatroid
end Applications.Matroid
