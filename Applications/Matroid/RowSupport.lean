import Applications.Matroid.DependencySupport

/-! # Row-space witnesses for closure and cocircuits -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Function
variable {k E : Type*} [Field k] {r : ℕ} (v : E → Fin r → k)

/-- Rows are evaluations of linear forms, including for nonspanning columns. -/
theorem mem_rowSpace_iff_linear (x : E → k) :
    x ∈ rowSpace v ↔ ∃ L : (Fin r → k) →ₗ[k] k, ∀ e, L (v e) = x e := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      exact ⟨LinearMap.proj i,fun _ ↦ rfl⟩
    | zero => exact ⟨0,fun _ ↦ rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨L,hL⟩ := hx
      obtain ⟨T,hT⟩ := hy
      exact ⟨L + T,fun e ↦ by simp [hL,hT]⟩
    | smul a x _ hx =>
      obtain ⟨L,hL⟩ := hx
      exact ⟨a • L,fun e ↦ by simp [hL]⟩
  rintro ⟨L,hL⟩
  exact (funext hL) ▸ linear_row_mem v L

theorem outside_span_iff_row (S : Set E) (e : E) :
    v e ∉ Submodule.span k (v '' S) ↔
      ∃ x ∈ rowSpace v, x e ≠ 0 ∧ ∀ i ∈ S, x i = 0 := by
  constructor
  · intro h
    obtain ⟨L,he,hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    refine ⟨_,linear_row_mem v L,he,?_⟩
    intro i hi
    have hz : L (v i) ∈ Submodule.map L (Submodule.span k (v '' S)) :=
      ⟨v i,Submodule.subset_span (mem_image_of_mem v hi),rfl⟩
    rwa [hm,Submodule.mem_bot] at hz
  rintro ⟨x,hx,he,h⟩ hn
  obtain ⟨L,hL⟩ := (mem_rowSpace_iff_linear v x).mp hx
  have hs : Submodule.span k (v '' S) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (hL i).trans (h i hi)
  exact he ((hL e).symm.trans (hs hn))

variable [Finite E] (hv : ∃ x, minor v x ≠ 0)

theorem outside_closure_iff_row (S : Set E) (e : E) :
    e ∉ (columnMatroid v hv).closure S ↔
      ∃ x ∈ rowSpace v, x e ≠ 0 ∧ ∀ i ∈ S, x i = 0 := by
  rw [column_closure,outside_span_iff_row]

theorem not_spanning_iff_row (K : Set E) :
    ¬ (columnMatroid v hv).Spanning Kᶜ ↔
      ∃ x ∈ rowSpace v, x ≠ 0 ∧ support x ⊆ K := by
  rw [_root_.Matroid.spanning_iff_ground_subset_closure (subset_univ _),not_subset]
  constructor
  · rintro ⟨e,_,he⟩
    obtain ⟨x,hx,hn,h⟩ := (outside_closure_iff_row v hv _ _).mp he
    refine ⟨x,hx,support_nonempty_iff.mp ⟨e,hn⟩,?_⟩
    exact fun i hi ↦ by_contra fun h' ↦ hi (h i h')
  rintro ⟨x,hx,hn,hs⟩
  obtain ⟨e,he⟩ := support_nonempty_iff.mpr hn
  refine ⟨e,mem_univ _,(outside_closure_iff_row v hv _ _).mpr ⟨x,hx,he,?_⟩⟩
  exact fun i hi ↦ by_contra fun h ↦ hi (hs h)

theorem dual_dep_iff_row (K : Set E) :
    (columnMatroid v hv)✶.Dep K ↔ ∃ x ∈ rowSpace v, x ≠ 0 ∧ support x ⊆ K := by
  rw [← not_spanning_iff_row v hv,← _root_.Matroid.not_indep_iff (subset_univ _),
    ← _root_.Matroid.coindep_def,_root_.Matroid.coindep_iff_compl_spanning (subset_univ _),
    PluckerCoordinates.native_ground]
  rw [sdiff_eq,univ_inter]

theorem column_isCocircuit (K : Set E) :
    (columnMatroid v hv).IsCocircuit K ↔
      Minimal (fun S ↦ ∃ x ∈ rowSpace v, x ≠ 0 ∧ support x = S) K :=
  circuit_iff_minimal_support (· ∈ rowSpace v) (dual_dep_iff_row v hv) K

end Applications.Matroid.FieldPlucker
