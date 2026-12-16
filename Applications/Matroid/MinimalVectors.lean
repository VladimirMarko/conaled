import Applications.Matroid.DependencySupport

/-! # Decomposition by minimal supports in field subspaces -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set
variable {k E : Type*} [Field k] {W : Submodule k (E → k)} {x : E → k}

/-- A vector in the subspace whose support is minimal among the
supports of nonzero members. -/
def MinimalVector (W : Submodule k (E → k)) (x : E → k) : Prop :=
  x ∈ W ∧ Minimal (fun S ↦ ∃ y ∈ W, y ≠ 0 ∧ support y = S) (support x)

theorem MinimalVector.ne_zero (hx : MinimalVector W x) : x ≠ 0 := by
  obtain ⟨y,_,hy,he⟩ := hx.2.prop
  rw [← support_nonempty_iff,← he]
  exact support_nonempty_iff.mpr hy

/-- Match a prescribed nonzero coordinate without introducing new labels.
Minimizing with the coordinate fixed already gives global minimality. -/
theorem exists_minimal_at (hx : x ∈ W) (hf : (support x).Finite) {e : E} (he : e ∈ support x) :
    ∃ y, MinimalVector W y ∧ support y ⊆ support x ∧ y e = x e := by
  let S := {s : Set E | s ⊆ support x ∧ ∃ y ∈ W, y e = x e ∧ support y = s}
  have hs : S.Finite := hf.powerset.subset fun _ h ↦ h.1
  obtain ⟨s,⟨hsub,y,hy,heq,rfl⟩,hm⟩ := hs.exists_minimal
    ⟨support x,Subset.rfl,x,hx,rfl,rfl⟩
  have hye : e ∈ support y := mem_support.mpr (heq.symm ▸ mem_support.mp he)
  refine ⟨y,⟨hy,⟨y,hy,support_nonempty_iff.mp ⟨e,hye⟩,rfl⟩,?_⟩,hsub,heq⟩
  rintro _ ⟨z,hz,hn,rfl⟩ hzy
  by_cases hze : e ∈ support z
  · let a := x e / z e
    have ha : a ≠ 0 := div_ne_zero he hze
    exact hm ⟨hzy.trans hsub,a • z,W.smul_mem a hz,div_mul_cancel₀ _ (mem_support.mp hze),
      support_const_smul_of_ne_zero _ _ ha⟩ hzy
  obtain ⟨i,hi⟩ := support_nonempty_iff.mpr hn
  let a := y i / z i
  have hs' : support (y - a • z) ⊆ support y := by
    intro j hj
    by_contra hj'
    have hzj : j ∉ support z := fun h ↦ hj' (hzy h)
    exact hj (by simp [notMem_support.mp hj',notMem_support.mp hzj])
  have hp : (y - a • z) e = x e := by simp [notMem_support.mp hze,heq]
  have hi' := hm ⟨hs'.trans hsub,_,W.sub_mem hy (W.smul_mem a hz),hp,rfl⟩ hs' (hzy hi)
  exact (hi' (by simp [a,div_mul_cancel₀ _ (mem_support.mp hi)])).elim

/-- Induction by removing a minimal vector, with strict support decrease. -/
theorem minimal_induction {P : (E → k) → Prop} (hx : x ∈ W) (hf : (support x).Finite)
    (zero : P 0) (step : ∀ u ∈ W, (support u).Finite → ∀ y, MinimalVector W y →
      support y ⊆ support u → support (u - y) ⊂ support u → P (u - y) → P u) :
    P x := by
  induction h : (support x).ncard using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : x = 0
    · exact hn.symm ▸ zero
    obtain ⟨e,he⟩ := support_nonempty_iff.mpr hn
    obtain ⟨y,hy,hs,hye⟩ := exists_minimal_at hx hf he
    have ht : support (x - y) ⊂ support x := by
      refine ⟨(support_sub x y).trans (union_subset Subset.rfl hs),?_⟩
      exact fun h ↦ h he (by simp [hye])
    exact step x hx hf y hy hs ht (ih _ (h ▸ ncard_lt_ncard ht hf)
      (W.sub_mem hx hy.1) (hf.subset ht.subset) rfl)

/-- The number of summands is bounded by the original support size,
even when the ambient label type is infinite. -/
theorem minimal_decomposition (hx : x ∈ W) (hf : (support x).Finite) :
    ∃ l : List (E → k), l.sum = x ∧ l.length ≤ (support x).ncard ∧
      ∀ y ∈ l, MinimalVector W y ∧ support y ⊆ support x := by
  apply minimal_induction hx hf
  · exact ⟨[],by simp⟩
  rintro u _ hu y hy hs ht ⟨l,hl,hn,hw⟩
  refine ⟨y :: l,by rw [List.sum_cons,hl,add_sub_cancel],?_,?_⟩
  · exact Nat.succ_le_of_lt (lt_of_le_of_lt hn (ncard_lt_ncard ht hu))
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hm
  · exact ⟨hy,hs⟩
  exact ⟨(hw z hm).1,(hw z hm).2.trans ht.subset⟩

theorem span_minimal_vectors [Finite E] (W : Submodule k (E → k)) :
    Submodule.span k {x | MinimalVector W x} = W := by
  refine le_antisymm (Submodule.span_le.mpr fun _ h ↦ h.1) ?_
  intro x hx
  apply minimal_induction hx (toFinite _)
  · exact Submodule.zero_mem _
  intro u _ _ y hy _ _ ih
  exact (add_sub_cancel y u) ▸ Submodule.add_mem _ (Submodule.subset_span hy) ih

end Applications.Matroid.FieldPlucker
