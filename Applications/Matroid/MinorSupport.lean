import Applications.Matroid.InsertCoordinates
import Mathlib.Combinatorics.Matroid.Minor.Contract

/-! # Native support of restricted and inserted coordinates -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Set Coefficients
open scoped _root_.Matroid
variable {E F : Type*} [Finite E] [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r : ℕ} {e : E}

/-- Remove the ambient slot as well as the label from the ground. -/
def onRemaining (e : E) (N : _root_.Matroid E) : _root_.Matroid (remaining e) :=
  N.comapOn univ Subtype.val

namespace PluckerCoordinates

theorem spans_remaining_iff {p : PluckerCoordinates F E r} (hp : p.Weak) :
    p.Spans (remaining e) ↔ ¬ (p.native hp).IsColoop e := by
  rw [_root_.Matroid.isColoop_iff_forall_mem_isBase]
  simp only [native_isBase,Spans,remaining,subset_compl_singleton_iff]
  push Not
  exact exists_congr fun _ ↦ and_comm

theorem occurs_iff {p : PluckerCoordinates F E (r+1)} (hp : p.Weak) :
    p.Occurs e ↔ (p.native hp).IsNonloop e := by
  constructor
  · rintro ⟨B,hb,he⟩
    exact ((native_isBase p hp B).mpr hb).indep.isNonloop_of_mem he
  intro h
  simpa only [native_isBase,Occurs] using h.exists_mem_isBase

omit [Finite E] in
private theorem base_remaining {N : _root_.Matroid E} (h : N.E = remaining e)
    (B : Set (remaining e)) :
    (onRemaining e N).IsBase B ↔ N.IsBase (Subtype.val '' B) := by
  have hb : BijOn (Subtype.val : remaining e → E) univ N.E := by
    rw [h]
    exact ⟨fun a _ ↦ a.property,Subtype.val_injective.injOn,
      fun a ha ↦ ⟨⟨a,ha⟩,mem_univ _,rfl⟩⟩
  exact (_root_.Matroid.comapOn_isBase_iff_of_bijOn hb).trans (and_iff_left (subset_univ _))

omit [Finite E] in
private theorem disjoint_removed (B : Set (remaining e)) :
    Disjoint (Subtype.val '' B) {e} := by
  rw [disjoint_singleton_right]
  rintro ⟨b,_,he⟩
  exact b.property he

theorem native_restrictTo {p : PluckerCoordinates F E r} (hp : p.Weak)
    (h : p.Spans (remaining e)) :
    (p.restrictTo _ h).native (hp.restrictTo h) = onRemaining e (p.native hp ＼ {e}) := by
  have hc : (p.native hp).Coindep {e} :=
    _root_.Matroid.indep_singleton.mpr
      ((_root_.Matroid.not_isLoop_iff (by simp)).mp ((spans_remaining_iff hp).mp h))
  apply _root_.Matroid.ext_isBase
  · simp [onRemaining]
  intro B _
  rw [native_isBase,restrictTo_isBase,base_remaining (by ext; simp [remaining]),
    hc.delete_isBase_iff,native_isBase,and_iff_left (disjoint_removed B)]

theorem native_insertAt {p : PluckerCoordinates F E (r+1)} (hp : p.Weak)
    (h : p.Occurs e) :
    (p.insertAt _ h).native (hp.insertAt h) = onRemaining e (p.native hp ／ {e}) := by
  have hi := _root_.Matroid.indep_singleton.mpr ((occurs_iff hp).mp h)
  apply _root_.Matroid.ext_isBase
  · simp [onRemaining]
  intro B _
  rw [native_isBase,insertAt_isBase,base_remaining (by ext; simp [remaining]),
    hi.contract_isBase_iff,native_isBase,and_iff_left (disjoint_removed B),union_singleton]

end PluckerCoordinates
end Applications.Matroid
