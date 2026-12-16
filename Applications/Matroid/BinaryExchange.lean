import Applications.Matroid.BinaryDimension
import Applications.Matroid.ExchangeComponents

/-! # Circuit differences and change of fundamental family -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Binary
open Set
open scoped symmDiff
variable {E : Type*} {M : _root_.Matroid E} {B C D : Set E} {x e f : E}

/-- Only one circuit is required, with no prescribed element or partition. -/
def CircuitDifferences (M : _root_.Matroid E) : Prop :=
  ∀ ⦃C D⦄, M.IsCircuit C → M.IsCircuit D → C ≠ D → ∃ K, M.IsCircuit K ∧ K ⊆ C ∆ D

/-- In a single extension of a basis, any circuit supplied by the
difference condition is forced. -/
private theorem forced (h : CircuitDifferences M) (hb : M.IsBase B)
    (hc : M.IsCircuit C) (hd : M.IsCircuit D) (hne : C ≠ D) (hs : C ∆ D ⊆ insert e B) :
    M.fundCircuit e B ⊆ C ∆ D := by
  obtain ⟨K,hk,ht⟩ := h hc hd hne
  rwa [← hk.eq_fundCircuit_of_subset hb.indep (ht.trans hs)]

/-- If the new fundamental circuit uses the entering label, it is
exactly the symmetric difference of the two old fundamental circuits. -/
theorem fundCircuit_exchange (h : CircuitDifferences M) (hb : M.IsBase B)
    (he : e ∉ B) (hb' : M.IsBase (insert e (B \ {x})))
    (hf : f ∈ M.E \ B) (hne : f ≠ e)
    (hu : e ∈ M.fundCircuit f (insert e (B \ {x}))) :
    M.fundCircuit f (insert e (B \ {x})) = M.fundCircuit e B ∆ M.fundCircuit f B := by
  let A := M.fundCircuit e B
  let F := M.fundCircuit f B
  let T := M.fundCircuit f (insert e (B \ {x}))
  have ha : M.IsCircuit A := hb.fundCircuit_isCircuit (hb'.subset_ground (Or.inl rfl)) he
  have hf' : f ∉ insert e (B \ {x}) := fun hf' ↦ hf.2 ((hf'.resolve_left hne).1)
  have hc : M.IsCircuit F := hb.fundCircuit_isCircuit hf.1 hf.2
  have ht : M.IsCircuit T := hb'.fundCircuit_isCircuit hf.1 hf'
  have sa : A ⊆ insert e B := M.fundCircuit_subset_insert _ _
  have sf : F ⊆ insert f B := M.fundCircuit_subset_insert _ _
  have st : T ⊆ insert f (insert e (B \ {x})) := M.fundCircuit_subset_insert _ _
  have fe : f ∈ F := M.mem_fundCircuit _ _
  have ft : f ∈ T := M.mem_fundCircuit _ _
  have ae : e ∈ A := M.mem_fundCircuit _ _
  have af : f ∉ A := fun hi ↦ hf.2 ((sa hi).resolve_left hne)
  have ef : e ∉ F := fun hi ↦ he ((sf hi).resolve_left (Ne.symm hne))
  have et : e ∈ T := hu
  have a : A ⊆ T ∆ F := forced h hb ht hc (fun heq ↦ ef (heq ▸ et)) (by
    intro i hi
    have hsf := @sf i
    have hst := @st i
    grind)
  have b : F ⊆ T ∆ A := forced h hb ht ha (fun heq ↦ af (heq ▸ ft)) (by
    intro i hi
    have hsa := @sa i
    have hst := @st i
    grind)
  have sub : A ∆ F ⊆ T := by
    intro i hi
    have ha := @a i
    have hb := @b i
    grind
  have c : T ⊆ A ∆ F :=
    forced h hb' ha hc (fun heq ↦ af (heq.symm ▸ fe)) (sub.trans st)
  exact Subset.antisymm c sub

theorem indicator_symmDiff (C D : Set E) :
    (C ∆ D).indicator (1 : E → ZMod 2) = C.indicator 1 + D.indicator 1 := by
  funext i
  have hz : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hc : i ∈ C <;> by_cases hd : i ∈ D <;> simp [mem_symmDiff,hc,hd,hz]

private theorem mem_fundamental_span (hb : M.IsBase B) (hc : M.IsCircuit C)
    (hs : C ⊆ insert e B) :
    C.indicator 1 ∈ Submodule.span (ZMod 2) (range (fundamentalVectors M B)) := by
  have he : e ∈ C := by
    rw [hc.eq_fundCircuit_of_subset hb.indep hs]
    exact M.mem_fundCircuit _ _
  have hn : e ∉ B := fun h ↦ hc.not_indep (hb.indep.subset (by simpa [h] using hs))
  exact Submodule.subset_span ⟨⟨e,hc.subset_ground he,hn⟩,by
    change (M.fundCircuit e B).indicator 1 = C.indicator (1 : E → ZMod 2)
    rw [hc.eq_fundCircuit_of_subset hb.indep hs]⟩

/-- The span of the fundamental family is independent of the chosen basis. -/
theorem fundamental_invariant [M.Finite] (h : CircuitDifferences M)
    (hb : M.IsBase B) (hd : M.IsBase D) :
    Submodule.span (ZMod 2) (range (fundamentalVectors M B)) =
      Submodule.span (ZMod 2) (range (fundamentalVectors M D)) := by
  apply invariant_of_exchange M
    (P := fun I ↦ Submodule.span (ZMod 2) (range (fundamentalVectors M I))) _ hb hd hb.finite
  intro I hi x _ e he hj
  let J := insert e (I \ {x})
  let := (show (M.E \ I).Finite from M.ground_finite.sdiff).fintype
  have := Module.Finite.span_of_finite (ZMod 2) (finite_range (fundamentalVectors M I))
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨f,hg,hn⟩,rfl⟩
    change (M.fundCircuit f J).indicator 1 ∈ _
    have hc := hj.fundCircuit_isCircuit hg hn
    have hs := M.fundCircuit_subset_insert f J
    by_cases hf : f ∈ I
    · apply mem_fundamental_span hi hc (e := e)
      intro i hmem
      rcases hs hmem with rfl | he' | h'
      · exact Or.inr hf
      · exact Or.inl he'
      exact Or.inr h'.1
    by_cases hu : e ∈ M.fundCircuit f J
    · have hne : f ≠ e := fun heq ↦ hn (Or.inl heq)
      rw [fundCircuit_exchange h hi he hj ⟨hg,hf⟩ hne hu,indicator_symmDiff]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨⟨e,hj.subset_ground (Or.inl rfl),he⟩,rfl⟩)
        (Submodule.subset_span ⟨⟨f,hg,hf⟩,rfl⟩)
    apply mem_fundamental_span hi hc (e := f)
    intro i hmem
    rcases hs hmem with he' | rfl | h'
    · exact Or.inl he'
    · exact (hu hmem).elim
    exact Or.inr h'.1
  rw [finrank_fundamental hi,finrank_fundamental hj]

theorem fundamental_span_of_differences [M.Finite] (h : CircuitDifferences M)
    (hb : M.IsBase B) :
    Submodule.span (ZMod 2) (range (fundamentalVectors M B)) = circuitSpan M := by
  refine le_antisymm (fundamental_le hb) (Submodule.span_le.mpr ?_)
  rintro _ ⟨C,hc,rfl⟩
  change M.IsCircuit C at hc
  obtain ⟨e,he⟩ := hc.nonempty
  obtain ⟨D,hd,hn,rfl⟩ := exists_fundCircuit hc he
  rw [fundamental_invariant h hb hd]
  exact Submodule.subset_span ⟨⟨e,hc.subset_ground he,hn⟩,rfl⟩

/-- Sum over a finite test set, allowing an infinite ambient label type. -/
private theorem sum_indicator_iff (C : Set E) (s : Finset E) :
    (∑ i ∈ s, C.indicator (1 : E → ZMod 2) i) = 0 ↔ Even (C ∩ (s : Set E)).ncard := by
  classical
  have hs : (↑(s.filter (· ∈ C)) : Set E) = C ∩ (s : Set E) := by
    ext
    simp [and_comm]
  simp only [indicator_apply,Pi.one_apply]
  rw [Finset.sum_boole,ZMod.natCast_eq_zero_iff_even,← ncard_coe_finset,hs]

/-- Even intersection with a fixed finite set is preserved by taking
binary linear combinations of indicator vectors. -/
theorem sum_eq_zero_of_even {K : Set E} (hk : K.Finite) {S : Set (Set E)}
    (h : ∀ C ∈ S, Even (C ∩ K).ncard) {x : E → ZMod 2}
    (hx : x ∈ Submodule.span (ZMod 2) ((fun C : Set E ↦ C.indicator 1) '' S)) :
    ∑ i ∈ hk.toFinset, x i = 0 := by
  let L := ∑ i ∈ hk.toFinset, (LinearMap.proj i : (E → ZMod 2) →ₗ[ZMod 2] ZMod 2)
  have hl : Submodule.span (ZMod 2) ((fun C : Set E ↦ C.indicator 1) '' S) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C,hc,rfl⟩
    change L (C.indicator 1) = 0
    unfold L
    rw [LinearMap.sum_apply]
    apply (sum_indicator_iff C hk.toFinset).mpr
    rw [Set.Finite.coe_toFinset]
    exact h C hc
  have hz : L x = 0 := hl hx
  simpa only [L,LinearMap.sum_apply,LinearMap.proj_apply] using hz

theorem even_of_differences [M.Finite] (h : CircuitDifferences M) : EvenIntersections M := by
  intro C K hc hk
  obtain ⟨e,he⟩ := hk.nonempty
  obtain ⟨B,hb,he',heq⟩ := exists_fundCocircuit hk he
  have hf := M.ground_finite.subset hk.subset_ground
  have hx := indicator_mem hc
  rw [← fundamental_span_of_differences h hb] at hx
  have hu : range (fundamentalVectors M B) =
      (fun D : Set E ↦ D.indicator (1 : E → ZMod 2)) ''
        (range fun i : ↥(M.E \ B) ↦ M.fundCircuit i B) := by
    rw [← range_comp]
    rfl
  rw [hu] at hx
  have hz := sum_eq_zero_of_even (S := range fun i : ↥(M.E \ B) ↦ M.fundCircuit i B) hf
    (fun _ ⟨i,hi⟩ ↦ by
      rw [← hi,heq]
      exact fundamental_even hb i.property he') hx
  simpa only [Set.Finite.coe_toFinset] using (sum_indicator_iff C hf.toFinset).mp hz

end Applications.Matroid.Binary
