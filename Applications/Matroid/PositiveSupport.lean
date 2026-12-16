import Applications.Matroid.PositiveAlternative

/-! # Simultaneous positive supports over ordered fields -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set
variable {k E : Type*} [Field k] [LinearOrder k] (W : Submodule k (E → k))

/-- Labels that can occur in the support of a nonnegative vector in the space. -/
def positiveSupport : Set E := {i | ∃ x ∈ W, 0 ≤ x ∧ 0 < x i}

theorem support_subset_positiveSupport {x : E → k} (hx : x ∈ W) (hn : 0 ≤ x) :
    support x ⊆ positiveSupport W :=
  fun i hi ↦ ⟨x,hx,hn,lt_of_le_of_ne (hn i) (Ne.symm hi)⟩

variable [IsStrictOrderedRing k]

/-- Adding witnesses preserves positivity at every previously covered label. -/
theorem simultaneous_positive {S : Set E} (hs : S.Finite) :
    S ⊆ positiveSupport W ↔ ∃ x ∈ W, 0 ≤ x ∧ ∀ i ∈ S, 0 < x i := by
  refine ⟨?_,fun ⟨x,hx,hn,h⟩ i hi ↦ ⟨x,hx,hn,h i hi⟩⟩
  induction S,hs using Set.Finite.induction_on with
  | empty => exact fun _ ↦ ⟨0,W.zero_mem,le_rfl,by simp⟩
  | @insert i S _ _ ih =>
    intro h
    obtain ⟨x,hx,hn,hp⟩ := h (mem_insert i S)
    obtain ⟨y,hy,hm,hq⟩ := ih ((subset_insert i S).trans h)
    refine ⟨x+y,W.add_mem hx hy,fun j ↦ add_nonneg (hn j) (hm j),?_⟩
    rintro j (rfl | hj)
    · exact add_pos_of_pos_of_nonneg hp (hm _)
    exact add_pos_of_nonneg_of_pos (hn j) (hq j hj)

theorem exists_positiveSupport [Finite E] :
    ∃ x ∈ W, 0 ≤ x ∧ support x = positiveSupport W := by
  obtain ⟨x,hx,hn,hp⟩ := (simultaneous_positive W (positiveSupport W).toFinite).mp le_rfl
  exact ⟨x,hx,hn,Subset.antisymm (support_subset_positiveSupport W hx hn)
    (fun i hi ↦ (hp i hi).ne')⟩

variable [Fintype E]
local notation "D" => W.orthogonalBilin (dotProductBilin k k)

theorem positiveSupport_orthogonal : positiveSupport D = (positiveSupport W)ᶜ := by
  ext i
  exact iff_not_comm.mp (positive_alternative W i)

/-- Strict positivity of the sum forces both supports, even when the
vectors realizing them are far from unique. -/
theorem strict_complementarity_iff {x y : E → k} (hx : x ∈ W) (hy : y ∈ D)
    (hn : 0 ≤ x) (hm : 0 ≤ y) :
    (∀ i, 0 < x i + y i) ↔ support x = positiveSupport W ∧ support y = positiveSupport D := by
  have a := support_subset_positiveSupport W hx hn
  have b := support_subset_positiveSupport D hy hm
  rw [positiveSupport_orthogonal] at b ⊢
  constructor
  · intro h
    refine ⟨Subset.antisymm a ?_,Subset.antisymm b ?_⟩
    · intro i hi
      exact fun hz ↦ b (show y i ≠ 0 from (show 0 < y i by simpa [hz] using h i).ne') hi
    intro i hi
    exact fun hz ↦ hi (a (show x i ≠ 0 from (show 0 < x i by simpa [hz] using h i).ne'))
  rintro ⟨ha,hb⟩ i
  by_cases hi : i ∈ positiveSupport W
  · have he : i ∈ support x := ha.symm ▸ hi
    exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hn i) (Ne.symm he)) (hm i)
  have he : i ∈ support y := by rw [hb]; exact hi
  exact add_pos_of_nonneg_of_pos (hn i) (lt_of_le_of_ne (hm i) (Ne.symm he))

theorem strict_complementarity :
    ∃ x ∈ W, ∃ y ∈ D, 0 ≤ x ∧ 0 ≤ y ∧ ∀ i, 0 < x i + y i := by
  obtain ⟨x,hx,hn,ha⟩ := exists_positiveSupport W
  obtain ⟨y,hy,hm,hb⟩ := exists_positiveSupport D
  exact ⟨x,hx,y,hy,hn,hm,(strict_complementarity_iff W hx hy hn hm).mpr ⟨ha,hb⟩⟩

theorem strict_feasibility :
    (∃ x ∈ W, ∀ i, 0 < x i) ↔ ¬ ∃ y ∈ D, 0 ≤ y ∧ y ≠ 0 := by
  constructor
  · rintro ⟨x,hx,hp⟩ ⟨y,hy,hm,he⟩
    apply he
    funext i
    by_contra hi
    exact (positive_alternative W i).mp ⟨x,hx,fun j ↦ (hp j).le,hp i⟩
      ⟨y,hy,hm,lt_of_le_of_ne (hm i) (Ne.symm hi)⟩
  intro h
  obtain ⟨x,hx,y,hy,_,hm,hp⟩ := strict_complementarity W
  have hz : y = 0 := by_contra fun he ↦ h ⟨y,hy,hm,he⟩
  exact ⟨x,hx,by simpa [hz] using hp⟩

end Applications.Matroid.FieldPlucker
