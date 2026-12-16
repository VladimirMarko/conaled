import Applications.Matroid.SeparatedCoordinates

/-! # Three-term relations for separated supports -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E ι : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [Nonempty ι] {n : ℕ} {p : ι → PluckerCoordinates F E (n+1)}

private theorem deletion_bound {x : Fin (n+2) → E} {B : Set E} (hb : B ⊆ range x)
    (j : Fin (n+2)) : (B \ range (x ∘ j.succAbove)).ncard ≤ 1 := by
  have hs : B \ range (x ∘ j.succAbove) ⊆ {x j} := by
    rintro z ⟨hz,hn⟩
    obtain ⟨a,rfl⟩ := hb hz
    by_cases he : a = j
    · exact congrArg x he
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq he
    exact (hn ⟨k,rfl⟩).elim
  exact (ncard_le_ncard hs).trans (by simp)

private theorem cons_bound {x : Fin (n+2) → E} {y : Fin n → E}
    {m : ℕ} (hd : (range x \ range y).ncard ≤ m) {B : Set E} (hb : B ⊆ range x)
    (j : Fin (n+2)) (hj : x j ∉ range y) :
    (B \ range (Fin.cons (x j) y)).ncard < m := by
  have hs : B \ range (Fin.cons (x j) y) ⊆ (range x \ range y) \ {x j} := by
    rw [Fin.range_cons]
    exact fun z hz ↦ ⟨⟨hb hz.1,fun h ↦ hz.2 (Or.inr h)⟩,fun h ↦ hz.2 (Or.inl h)⟩
  apply lt_of_le_of_lt (ncard_le_ncard hs (finite_range x).sdiff.sdiff)
  rw [ncard_sdiff_singleton_of_mem (show x j ∈ range x \ range y from
    ⟨mem_range_self j,hj⟩)]
  have := ncard_pos (s := range x \ range y) (finite_range x).sdiff |>.mpr
    (show (range x \ range y).Nonempty from ⟨_,mem_range_self j,hj⟩)
  omega

/-- A deletion omits at most one label. A nonrepeated cons head
accounts for one of the labels in the set difference. -/
theorem relationTerms_eq_of_bound {q t : PluckerCoordinates F E (n+1)}
    {x : Fin (n+2) → E} {y : Fin n → E} {m : ℕ} (hm : 2 ≤ m)
    (hd : (range x \ range y).ncard ≤ m) {B : Set E} (hs : B ⊆ range x)
    (heq : ∀ z, (B \ range z).ncard < m → q z = t z) :
    q.relationTerms x y = t.relationTerms x y := by
  funext j
  unfold relationTerms
  rw [heq _ (lt_of_le_of_lt (deletion_bound hs j) hm)]
  by_cases hj : x j ∈ range y
  · obtain ⟨k,hk⟩ := hj
    let z : Fin (n+1) → E := Fin.cons (x j) y
    have he : z k.succ = z 0 := by simpa [z] using hk
    rw [q.repeated _ _ _ (Fin.succ_ne_zero k) he,
      t.repeated _ _ _ (Fin.succ_ne_zero k) he]
  rw [heq _ (cons_bound hd hs j hj)]

/-- Agreement within two replacements of a subset of the long tuple
determines every signed term of this three-term relation. -/
theorem relationTerms_eq_of_near {q t : PluckerCoordinates F E (n+1)}
    {x : Fin (n+2) → E} {y : Fin n → E} (hd : (range x \ range y).ncard = 3)
    {B : Set E} (hs : B ⊆ range x)
    (heq : ∀ z, (B \ range z).ncard ≤ 2 → q z = t z) :
    q.relationTerms x y = t.relationTerms x y :=
  relationTerms_eq_of_bound (m := 3) (by decide) hd.le hs (fun z hz ↦ heq z (by omega))

namespace Separated

/-- A supported deletion selects a member for the entire relation. With no
supported deletion the relation in every member is identically zero. -/
theorem relationTerms_eq (h : Separated p) (x : Fin (n+2) → E) (y : Fin n → E)
    (hd : (range x \ range y).ncard = 3) :
    ∃ i, h.glue.relationTerms x y = (p i).relationTerms x y := by
  by_cases hn : ∃ j : Fin (n+2), h.glue.IsBase (range (x ∘ j.succAbove))
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨i,hi⟩ := (h.glue_isBase_iff _).mp ha
    have hs : range (x ∘ a.succAbove) ⊆ range x := range_comp_subset_range _ _
    exact ⟨i,relationTerms_eq_of_near hd hs (h.glue_eq_of_near hi)⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨i, ?_⟩
    funext j
    have hz : h.glue (x ∘ j.succAbove) = 0 := by
      by_contra he
      exact hn ⟨j,⟨_,rfl,he⟩⟩
    simp only [relationTerms, hz, (h.glue_eq_zero_iff _).mp hz i, mul_zero, zero_mul]

theorem threeTerm {r : ℕ} {q : ι → PluckerCoordinates F E r}
    (h : Separated q) (hq : ∀ i, (q i).ThreeTerm) : h.glue.ThreeTerm := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y hd
    obtain ⟨i,he⟩ := h.relationTerms_eq x y hd
    rw [he]
    exact hq i x y hd

end Separated
end Applications.Matroid.PluckerCoordinates
