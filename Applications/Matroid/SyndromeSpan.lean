import Applications.Matroid.ProjectiveColumns
import Applications.Matroid.CodeSyndrome
import Applications.Matroid.CodeConnectivity

/-! # The reachable check states are the intersection of two column spans -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Set Function ColumnReduction
variable {k E : Type*} [Field k] [Fintype E] {r : ℕ} (v : E → Fin r → k) (S : Set E)

theorem columnMap_mem {x : E → k} (hx : support x ⊆ S) :
    columnMap v x ∈ columnSpan v S := by
  have he : columnMap v x = ∑ e, x e • v e := by
    funext i
    change ∑ e, v e i * x e = _
    simp [Finset.sum_apply,mul_comm]
  rw [he]
  apply Submodule.sum_mem
  intro e _
  by_cases h : e ∈ S
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem v h))
  rw [notMem_support.mp (mt (@hx e) h),zero_smul]
  exact Submodule.zero_mem _

theorem mem_columnSpan (z : Fin r → k) :
    z ∈ columnSpan v S ↔ ∃ x, support x ⊆ S ∧ columnMap v x = z := by
  classical
  refine ⟨fun h ↦ ?_,by rintro ⟨x,hx,rfl⟩; exact columnMap_mem v S hx⟩
  suffices z ∈ (LinearMap.ker (eraseCoordinates k S)).map (columnMap v) by
    simpa only [Submodule.mem_map,mem_ker_eraseCoordinates] using this
  apply (Submodule.span_le.mpr ?_ : columnSpan v S ≤ _) h
  rintro _ ⟨e,he,rfl⟩
  refine ⟨Pi.single e 1,(mem_ker_eraseCoordinates S).mpr ?_,Recovery.columnMap_single v e⟩
  intro i hi
  by_contra hn
  exact hi (Pi.single_eq_of_ne (show i ≠ e from fun h ↦ hn (h.symm ▸ he)) _)

/-- Syndrome accumulated on S, whether or not x satisfies the checks. -/
def contribution (x : E → k) : Fin r → k := columnMap v (S.indicator x)

theorem contribution_mem (x : E → k) : contribution v S x ∈ columnSpan v S :=
  columnMap_mem v S support_indicator_subset

theorem contribution_eq (x : E → k) :
    contribution v S x = columnMap v (extendWord S (x ∘ Subtype.val)) := by
  apply congrArg (columnMap v)
  funext i
  by_cases hi : i ∈ S
  · rw [indicator_of_mem hi]
    exact (extendWord_val S (x ∘ Subtype.val) ⟨i,hi⟩).symm
  rw [indicator_of_notMem hi,extendWord_zero _ _ hi]

theorem contribution_add_compl (x : E → k) :
    contribution v S x + contribution v Sᶜ x = columnMap v x := by
  rw [contribution_eq,contribution_eq,← map_add,split_word]

theorem partialSyndrome_range :
    (partialSyndrome (dependencySpace v) S (columnMap v)).range =
      columnSpan v S ⊓ columnSpan v Sᶜ := by
  ext z
  constructor
  · rintro ⟨⟨_,x,rfl⟩,rfl⟩
    change columnMap v (extendWord S (x.val ∘ Subtype.val)) ∈ _
    rw [← contribution_eq]
    have h := contribution_add_compl v S x.val
    rw [show columnMap v x.val = 0 from x.property] at h
    refine ⟨contribution_mem v S _,?_⟩
    rw [eq_neg_of_add_eq_zero_left h]
    exact Submodule.neg_mem _ (contribution_mem v Sᶜ _)
  rintro ⟨hs,ht⟩
  obtain ⟨x,hx,rfl⟩ := (mem_columnSpan v S z).mp hs
  obtain ⟨y,hy,he⟩ := (mem_columnSpan v Sᶜ _).mp ht
  have hm : x - y ∈ dependencySpace v := by
    change columnMap v (x - y) = 0
    rw [map_sub,he,sub_self]
  have hp : x ∘ (Subtype.val : S → E) ∈ puncture (dependencySpace v) S := by
    refine (mem_puncture _ _).mpr ⟨_,hm,?_⟩
    funext i
    have hz : y i = 0 := notMem_support.mp (mt (@hy i) (not_not.mpr i.property))
    simp [hz]
  exact ⟨⟨_,hp⟩,congrArg (columnMap v) (extendWord_restrict S hx)⟩

end Applications.Matroid.FieldPlucker
