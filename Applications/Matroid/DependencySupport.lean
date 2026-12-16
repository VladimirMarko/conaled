import Applications.Matroid.ColumnGeometry
import Applications.Matroid.FieldGrassmannian

/-! # Circuits as minimal supports of column dependencies -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Function Set
variable {k E : Type*} [Field k] {r : ℕ} {C : Set E}

/-- On a minimal nonzero support, any two vectors of the subspace
with that support differ by a unit. -/
theorem unit_smul_of_minimal_support {W : Submodule k (E → k)}
    (hc : Minimal (fun S ↦ ∃ x ∈ W, x ≠ 0 ∧ support x = S) C)
    {x y : E → k} (hx : x ∈ W) (hy : y ∈ W) (hxc : support x = C) (hyc : support y = C) :
    ∃ a : kˣ, y = (a : k) • x := by
  obtain ⟨z,_,hz,hzc⟩ := hc.prop
  obtain ⟨e,he⟩ := support_nonempty_iff.mpr hz
  rw [hzc] at he
  have hxe : x e ≠ 0 := mem_support.mp (hxc.symm ▸ he)
  have hye : y e ≠ 0 := mem_support.mp (hyc.symm ▸ he)
  let a := y e / x e
  refine ⟨Units.mk0 a (div_ne_zero hye hxe),?_⟩
  change y = a • x
  rw [← sub_eq_zero]
  by_contra hn
  have hs : support (y - a • x) ⊆ C := by
    intro i hi
    by_contra h
    have hx0 : x i = 0 := notMem_support.mp (by rwa [hxc])
    have hy0 : y i = 0 := notMem_support.mp (by rwa [hyc])
    exact hi (by simp [hx0,hy0])
  have he' := hc.2 ⟨_,W.sub_mem hy (W.smul_mem a hx),hn,rfl⟩ hs he
  exact he' (by simp [a,hxe])

variable [Fintype E] (v : E → Fin r → k)

/-- The kernel condition as a vector sum, including the zero coefficients. -/
theorem mem_dependencySpace_iff_sum (x : E → k) :
    x ∈ dependencySpace v ↔ ∑ e, x e • v e = 0 := by
  rw [mem_dependencySpace,funext_iff]
  simp [Finset.sum_apply,mul_comm]

theorem linearIndepOn_iff_dependency (I : Set E) :
    LinearIndepOn k v I ↔ ∀ x ∈ dependencySpace v, support x ⊆ I → x = 0 := by
  classical
  rw [linearIndepOn_iff'']
  constructor
  · intro h x hx hs
    let t := (support x).toFinset
    have ht : (t : Set E) = support x := by simp [t]
    have hoff : ∀ i ∉ t, x i = 0 := by simp [t]
    have hz : ∑ i ∈ t, x i • v i = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ t) (fun i _ hi ↦ by simp [hoff i hi])]
      exact (mem_dependencySpace_iff_sum v x).mp hx
    funext i
    by_cases hi : i ∈ t
    · exact h t x (ht.symm ▸ hs) hoff hz i hi
    exact hoff i hi
  · intro h t g ht hoff hz i _
    have hg : g ∈ dependencySpace v := by
      rw [mem_dependencySpace_iff_sum,← hz]
      exact (Finset.sum_subset (Finset.subset_univ t) (fun j _ hj ↦ by simp [hoff j hj])).symm
    have hs : support g ⊆ (t : Set E) := fun j hj ↦ by_contra fun hn ↦ hj (hoff j hn)
    exact congrFun (h g hg (hs.trans ht)) i

variable (hv : ∃ x, minor v x ≠ 0)

theorem column_dep (I : Set E) :
    (columnMatroid v hv).Dep I ↔ ∃ x ∈ dependencySpace v, x ≠ 0 ∧ support x ⊆ I := by
  rw [← _root_.Matroid.not_indep_iff (show I ⊆ (columnMatroid v hv).E from subset_univ _),
    column_indep,linearIndepOn_iff_dependency]
  push Not
  simp only [and_comm]

omit [Fintype E] in
/-- A support test for dependence identifies the circuits. No closure
properties of the family of functions are needed. -/
theorem circuit_iff_minimal_support {A : Type*} [Zero A] {M : _root_.Matroid E}
    (P : (E → A) → Prop) (h : ∀ I, M.Dep I ↔ ∃ x, P x ∧ x ≠ 0 ∧ support x ⊆ I) (C : Set E) :
    M.IsCircuit C ↔ Minimal (fun S ↦ ∃ x, P x ∧ x ≠ 0 ∧ support x = S) C := by
  rw [_root_.Matroid.isCircuit_iff]
  constructor
  · rintro ⟨hd,hm⟩
    obtain ⟨x,hx,hn,hs⟩ := (h C).mp hd
    refine ⟨⟨x,hx,hn,hm ((h _).mpr ⟨x,hx,hn,Subset.rfl⟩) hs⟩,?_⟩
    rintro _ ⟨y,hy,hn,rfl⟩ hs
    exact (hm ((h _).mpr ⟨y,hy,hn,Subset.rfl⟩) hs).ge
  · rintro ⟨⟨x,hx,hn,rfl⟩,hm⟩
    refine ⟨(h _).mpr ⟨x,hx,hn,Subset.rfl⟩,?_⟩
    intro D hd hs
    obtain ⟨y,hy,hn,ht⟩ := (h D).mp hd
    exact hs.antisymm ((hm ⟨y,hy,hn,rfl⟩ (ht.trans hs)).trans ht)

theorem column_isCircuit (C : Set E) :
    (columnMatroid v hv).IsCircuit C ↔
      Minimal (fun S ↦ ∃ x ∈ dependencySpace v, x ≠ 0 ∧ support x = S) C :=
  circuit_iff_minimal_support (· ∈ dependencySpace v) (column_dep v hv) C

end Applications.Matroid.FieldPlucker
