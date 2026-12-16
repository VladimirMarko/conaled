import Applications.Matroid.BinaryExchange
import Applications.Matroid.DependencyDecomposition

/-! # Intrinsic binary cycles and disjoint circuit partitions -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open Set Function FieldPlucker
open scoped symmDiff
variable {E : Type*} {M : _root_.Matroid E} {C D : Set E} {x : E → ZMod 2}

/-- The empty list is allowed, so the empty set is a cycle. -/
def CircuitPartition (M : _root_.Matroid E) (S : Set E) : Prop :=
  ∃ l : List (Set E), l.Pairwise Disjoint ∧ S = ⋃ C ∈ l, C ∧ ∀ C ∈ l, M.IsCircuit C

theorem support_indicator (S : Set E) : support (S.indicator (1 : E → ZMod 2)) = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem support_ground (hx : x ∈ circuitSpan M) : support x ⊆ M.E := by
  intro i hi
  by_contra hn
  exact hi (vanish_off_ground hx hn)

variable [M.Finite]

/-- A fundamental cocircuit isolates any one label of an independent
support. Parity would then force the coefficient there to vanish. -/
theorem dependent_support (h : EvenIntersections M) (hx : x ∈ circuitSpan M) (hn : x ≠ 0) :
    M.Dep (support x) := by
  rw [← _root_.Matroid.not_indep_iff (support_ground hx)]
  intro hi
  obtain ⟨B,hb,hs⟩ := hi.exists_isBase_superset
  obtain ⟨e,he⟩ := support_nonempty_iff.mpr hn
  have hk := _root_.Matroid.fundCocircuit_isCocircuit (hs he) hb
  have hf := M.ground_finite.subset hk.subset_ground
  have hz := sum_eq_zero_of_even (S := {C | M.IsCircuit C}) hf (fun C hc ↦ h C _ hc hk) hx
  rw [Finset.sum_eq_single e] at hz
  · exact he hz
  · intro i hi hne
    rw [Set.Finite.mem_toFinset] at hi
    exact notMem_support.mp fun hi' ↦
      ((M.fundCocircuit_subset_insert_compl e B hi).resolve_left hne).2 (hs hi')
  simp [M.mem_fundCocircuit]

theorem minimal_isCircuit (h : EvenIntersections M) (hx : MinimalVector (circuitSpan M) x) :
    M.IsCircuit (support x) := by
  obtain ⟨C,hs,hc⟩ := (dependent_support h hx.1 hx.ne_zero).exists_isCircuit_subset
  have hn : C.indicator (1 : E → ZMod 2) ≠ 0 :=
    support_nonempty_iff.mp (by rw [support_indicator]; exact hc.nonempty)
  have ht := hx.2.2 ⟨_,indicator_mem hc,hn,support_indicator C⟩ hs
  rwa [Subset.antisymm ht hs]

theorem partition_of_even (h : EvenIntersections M) (hx : x ∈ circuitSpan M) :
    CircuitPartition M (support x) := by
  obtain ⟨l,hp,he,hm⟩ := disjoint_decomposition hx (M.ground_finite.subset (support_ground hx))
  refine ⟨l,hp,he,fun C hc ↦ ?_⟩
  obtain ⟨y,hy,rfl⟩ := hm C hc
  exact minimal_isCircuit h hy

omit [M.Finite] in
theorem differences_of_partitions
    (h : ∀ ⦃C D⦄, M.IsCircuit C → M.IsCircuit D → CircuitPartition M (C ∆ D)) :
    CircuitDifferences M := by
  intro C D hc hd hne
  obtain ⟨l,_,he,hl⟩ := h hc hd
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr (Set.symmDiff_eq_empty.not.mpr hne)
  rw [he] at hi ⊢
  obtain ⟨K,hk,_⟩ := mem_iUnion₂.mp hi
  exact ⟨K,hl K hk,fun _ hj ↦ mem_iUnion₂.mpr ⟨K,hk,hj⟩⟩

omit [M.Finite] in
theorem partition_symmDiff
    (h : ∀ x ∈ circuitSpan M, CircuitPartition M (support x))
    (hc : M.IsCircuit C) (hd : M.IsCircuit D) : CircuitPartition M (C ∆ D) := by
  have hx := h _ ((circuitSpan M).add_mem (indicator_mem hc) (indicator_mem hd))
  rwa [← indicator_symmDiff,support_indicator] at hx

theorem even_iff_differences (M : _root_.Matroid E) [M.Finite] :
    EvenIntersections M ↔ CircuitDifferences M :=
  ⟨fun h ↦ differences_of_partitions fun _ _ hc hd ↦
    partition_symmDiff (fun _ ↦ partition_of_even h) hc hd,even_of_differences⟩

theorem even_iff_partitions (M : _root_.Matroid E) [M.Finite] :
    EvenIntersections M ↔ ∀ x ∈ circuitSpan M, CircuitPartition M (support x) :=
  ⟨fun h _ ↦ partition_of_even h,fun h ↦ even_of_differences
    (differences_of_partitions fun _ _ hc hd ↦ partition_symmDiff h hc hd)⟩

theorem CircuitDifferences.partition (h : CircuitDifferences M)
    (hc : M.IsCircuit C) (hd : M.IsCircuit D) : CircuitPartition M (C ∆ D) :=
  partition_symmDiff ((even_iff_partitions M).mp (even_of_differences h)) hc hd

end Applications.Matroid.Binary
