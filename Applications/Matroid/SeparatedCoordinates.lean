import Applications.Matroid.GrassmannPlucker

/-! # Gluing alternating coordinates on separated supports -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E ι : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] {r : ℕ}

/-- Bases from different members differ by at least three replacements. -/
def Separated (p : ι → PluckerCoordinates F E r) : Prop :=
  ∀ ⦃i j B D⦄, (p i).IsBase B → (p j).IsBase D → (B \ D).ncard ≤ 2 → i = j

namespace Separated
variable {p : ι → PluckerCoordinates F E r}

theorem scale (h : Separated p) (u : ι → Fˣ) :
    Separated (fun i ↦ (p i).scale (u i)) :=
  fun _ _ _ _ hb hd ↦ h ((scale_isBase _ _ _).mp hb) ((scale_isBase _ _ _).mp hd)

theorem subsingleton (h : Separated p) (hr : r ≤ 2) : Subsingleton ι := by
  constructor
  intro i j
  obtain ⟨x,hx⟩ := (p i).nonzero
  obtain ⟨D,hd⟩ := (p j).exists_base
  have hb := ((p i).isBase_range _).mpr hx
  exact h hb hd ((ncard_le_ncard sdiff_subset (finite_range x)).trans (hb.ncard.trans_le hr))

open Classical in
private def value (p : ι → PluckerCoordinates F E r) (x : Fin r → E) : F :=
  if hn : ∃ i, p i x ≠ 0 then p hn.choose x else 0

private theorem value_eq (h : Separated p) {i : ι} {x : Fin r → E} (hx : p i x ≠ 0) :
    value p x = p i x := by
  have hn : ∃ j, p j x ≠ 0 := ⟨i,hx⟩
  rw [value, dite_eq_left hn]
  have he := h ((p hn.choose).isBase_range x |>.mpr hn.choose_spec)
    ((p i).isBase_range x |>.mpr hx) (by simp)
  rw [he]

private theorem value_zero {x : Fin r → E} (hz : ∀ i, p i x = 0) : value p x = 0 := by
  simp [value,hz]

variable [Nonempty ι]

/-- The unique supported value at each tuple, or zero off the union. -/
def glue (h : Separated p) : PluckerCoordinates F E r where
  toFun := value p
  nonzero := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨x,hx⟩ := (p i).nonzero
    exact ⟨x, by rw [value_eq h hx]; exact hx⟩
  repeated x a b hab he := value_zero fun i ↦ (p i).repeated x a b hab he
  swap x a b hab := by
    by_cases hn : ∃ i, p i x ≠ 0
    · obtain ⟨i,hi⟩ := hn
      have hs := (p i).swap x a b hab
      rw [value_eq h (show p i (x ∘ Equiv.swap a b) ≠ 0 from
        hs.symm ▸ mul_ne_zero Tract.epsilon_ne_zero hi), value_eq h hi, hs]
    push Not at hn
    rw [value_zero hn, value_zero (fun i ↦ by rw [(p i).swap x a b hab, hn, mul_zero]), mul_zero]

theorem glue_eq (h : Separated p) {i : ι} {x : Fin r → E} (hx : p i x ≠ 0) :
    h.glue x = p i x := value_eq h hx

theorem glue_eq_zero_iff (h : Separated p) (x : Fin r → E) :
    h.glue x = 0 ↔ ∀ i, p i x = 0 := by
  refine ⟨fun hz i ↦ ?_, value_zero⟩
  by_contra hi
  exact hi ((h.glue_eq hi).symm.trans hz)

theorem glue_isBase_iff (h : Separated p) (B : Set E) :
    h.glue.IsBase B ↔ ∃ i, (p i).IsBase B := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    rw [Ne, glue_eq_zero_iff, not_forall] at hx
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,x,rfl,hi⟩
  · rintro ⟨i,x,rfl,hi⟩
    exact ⟨x,rfl,by rw [h.glue_eq hi]; exact hi⟩

/-- Near any basis of a member, even its zeros are preserved. -/
theorem glue_eq_of_near (h : Separated p) {i : ι} {B : Set E} (hb : (p i).IsBase B)
    (x : Fin r → E) (hd : (B \ range x).ncard ≤ 2) : h.glue x = p i x := by
  by_cases hn : ∃ j, p j x ≠ 0
  · obtain ⟨j,hj⟩ := hn
    rw [h hb ((p j).isBase_range x |>.mpr hj) hd, h.glue_eq hj]
  push Not at hn
  exact ((h.glue_eq_zero_iff x).mpr hn).trans (hn i).symm

theorem glue_of_subsingleton [Subsingleton ι] (h : Separated p) (i : ι) :
    h.glue = p i := by
  apply PluckerCoordinates.ext
  intro x
  by_cases hx : p i x = 0
  · rw [hx, glue_eq_zero_iff]
    exact fun j ↦ by rw [Subsingleton.elim j i,hx]
  exact h.glue_eq hx

/-- Relative component scales survive passage to global projective classes. -/
theorem scalarEquivalent_scale_iff (h : Separated p) (u : ι → Fˣ) :
    (h.scale u).glue.ScalarEquivalent h.glue ↔ ∃ w, ∀ i, u i = w := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,fun i ↦ ?_⟩
    obtain ⟨x,hx⟩ := (p i).nonzero
    have hu : (p i).scale (u i) x ≠ 0 := mul_ne_zero (u i).ne_zero hx
    have he := congrArg (fun q : PluckerCoordinates F E r ↦ q x) hw
    change (h.scale u).glue x = h.glue.scale w x at he
    rw [(h.scale u).glue_eq (i := i) hu, scale_apply, scale_apply, h.glue_eq hx] at he
    exact Units.ext (mul_right_cancel₀ hx he)
  · rintro ⟨w,hw⟩
    refine ⟨w,PluckerCoordinates.ext ?_⟩
    intro x
    by_cases hn : ∃ i, p i x ≠ 0
    · obtain ⟨i,hi⟩ := hn
      have hu : (p i).scale (u i) x ≠ 0 := mul_ne_zero (u i).ne_zero hi
      rw [(h.scale u).glue_eq (i := i) hu, scale_apply, scale_apply, h.glue_eq hi, hw]
    push Not at hn
    rw [scale_apply, (h.glue_eq_zero_iff x).mpr hn, mul_zero, glue_eq_zero_iff]
    intro i
    simp [hn]

end Separated
end Applications.Matroid.PluckerCoordinates
