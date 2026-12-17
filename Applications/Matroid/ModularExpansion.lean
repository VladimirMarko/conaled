import Applications.Matroid.ModularElimination
import Applications.Matroid.CircuitExpansion

/-! # Fundamental expansions and modular elimination at each family size -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Set Function Coefficients CircuitUnion FundamentalRows
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {M : _root_.Matroid E} {X : Set (E → F)} {u w : E → F} {v : E → E → F}
  {S B U T : Set E} {z : E} {m : ℕ}

namespace CircuitUnion
variable [Finite E]

/-- Removing n labels without changing the span leaves an independent
set exactly when the union has height n. -/
theorem height_iff_indep (hu : Covered M.IsCircuit U) (ht : T ⊆ U)
    (hs : U ⊆ M.closure (U \ T)) :
    Height M.IsCircuit U T.ncard ↔ M.Indep (U \ T) := by
  have he : U ⊆ M.E := hs.trans (M.closure_subset_ground _)
  obtain ⟨I,hi⟩ := M.exists_isBasis (U \ T) (sdiff_subset.trans he)
  have hb : M.IsBasis I U := by
    refine hi.isBasis_of_closure_eq_closure (hi.subset.trans sdiff_subset) ?_ he
    exact Subset.antisymm (M.closure_subset_closure sdiff_subset)
      ((M.closure_subset_closure hs).trans (M.closure_closure _).subset)
  have hn := height hu hb
  constructor
  · intro h
    have hle := h.2 hn.1
    have heq := ncard_sdiff_add_ncard_of_subset hb.subset
    have ht' := ncard_sdiff_add_ncard_of_subset ht
    rw [← eq_of_subset_of_ncard_le hi.subset (by omega)]
    exact hi.indep
  intro h
  have ht' := height hu (_root_.Matroid.isBasis_iff_indep_subset_closure.mpr
    ⟨h,sdiff_subset,hs⟩)
  rwa [sdiff_sdiff_cancel_left ht] at ht'

end CircuitUnion

namespace ModularFamily

omit [NullRelation F] [Tract F] in
private theorem supports_eq (sig : IsSignature M.IsCircuit X) :
    CircuitFamily.IsSupport X = M.IsCircuit :=
  funext fun C => propext (sig.supports C)

omit [NullRelation F] [Tract F] in
private theorem cover (sig : IsSignature M.IsCircuit X) (hu : u ∈ X)
    (hv : ∀ y ∈ S, v y ∈ X) : Covered M.IsCircuit (circuitUnion u v S) := by
  intro i hi
  rcases hi with h|h
  · exact ⟨_,(sig.supports _).mp (mem_image_of_mem support hu),h,subset_union_left⟩
  obtain ⟨y,hy,hi⟩ := mem_iUnion₂.mp h
  exact ⟨_,(sig.supports _).mp (mem_image_of_mem support (hv y hy)),hi,
    fun _ hk => Or.inr (mem_biUnion hy hk)⟩

variable (h : EliminationData X u v S z) (sig : IsSignature M.IsCircuit X)
include h sig

private theorem span :
    circuitUnion u v S ⊆ M.closure (circuitUnion u v S \ insert z S) := by
  let U := circuitUnion u v S
  let R := U \ insert z S
  have hu := cover sig h.primary h.auxiliary
  have hg : U ⊆ M.E := by
    intro i hi
    obtain ⟨C,hc,hic,_⟩ := hu i hi
    exact hc.subset_ground hic
  have hr : R ⊆ M.closure R := M.subset_closure R (sdiff_subset.trans hg)
  have hy (y) (hy : y ∈ S) : y ∈ M.closure R := by
    have hc := (sig.supports _).mp (mem_image_of_mem support (h.auxiliary y hy))
    apply M.closure_subset_closure _ (hc.mem_closure_sdiff_singleton_of_mem (h.pivot hy))
    rintro i ⟨hi,hne⟩
    refine ⟨Or.inr (mem_biUnion hy hi),?_⟩
    rintro (rfl|his)
    · exact h.outside y hy hi
    exact h.private_pivot y hy i his hne hi
  have hz : z ∈ M.closure R := by
    have hc := (sig.supports _).mp (mem_image_of_mem support h.primary)
    apply (M.closure_closure R).subset
    apply M.closure_subset_closure _ (hc.mem_closure_sdiff_singleton_of_mem h.outstanding)
    rintro i ⟨hi,hne⟩
    by_cases his : i ∈ S
    · exact hy i his
    exact hr ⟨Or.inl hi,fun h => h.elim hne his⟩
  have hs : U ⊆ M.closure R := by
    intro i hi
    by_cases he : i = z
    · exact he.symm ▸ hz
    by_cases his : i ∈ S
    · exact hy i his
    exact hr ⟨hi,by simp [he,his]⟩
  exact hs

omit h in
theorem residue [Finite E] (a : ModularFamily X u v S z) :
    M.IsBasis (circuitUnion u v S \ insert z S) (circuitUnion u v S) := by
  have hu := cover sig a.primary a.auxiliary
  have hs := span a.toEliminationData sig
  have ht : insert z S ⊆ circuitUnion u v S :=
    (insert_subset_iff.mpr ⟨a.outstanding,a.common⟩).trans subset_union_left
  have hh := a.modular
  rw [supports_eq sig,← ncard_insert_of_notMem a.fresh] at hh
  exact _root_.Matroid.isBasis_iff_indep_subset_closure.mpr
    ⟨(height_iff_indep hu ht hs).mp hh,sdiff_subset,hs⟩

omit h sig in
private theorem gap (a : EliminationData X u v S z)
    (hg : circuitUnion u v S \ B = insert z S) :
    support u \ B = insert z S := by
  refine Subset.antisymm (hg ▸ sdiff_subset_sdiff_left subset_union_left) ?_
  intro i hi
  exact ⟨insert_subset_iff.mpr ⟨a.outstanding,a.common⟩ hi,
    (show i ∈ circuitUnion u v S \ B from hg.symm ▸ hi).2⟩

private theorem terms (hb : M.IsBase B) (hg : circuitUnion u v S \ B = insert z S)
    (hw : ∀ i, w i = u z * column M X B z i) (i : E) :
    eliminationTerms u v S z w i = CircuitExpansion.equation M X B u i := by
  classical
  have hout : insert z S ⊆ support u \ B := (gap h hg).symm.subset
  funext a
  rcases a with y|a
  · by_cases he : y = z
    · subst y
      simp [eliminationTerms,CircuitExpansion.equation,(hout (mem_insert _ _)).2,hw]
    by_cases hy : y ∈ S
    · have hc := (sig.supports _).mp (mem_image_of_mem support (h.auxiliary y hy))
      have hs : support (v y) ⊆ insert y B := by
        intro x hx
        by_cases hxB : x ∈ B
        · exact Or.inr hxB
        have hx' := hg.subset (show x ∈ circuitUnion u v S \ B from
          ⟨Or.inr (mem_biUnion hy hx),hxB⟩)
        rcases hx' with rfl|hxs
        · exact (h.outside y hy hx).elim
        exact Or.inl (by_contra fun hn => h.private_pivot y hy x hxs hn hx)
      have hk := hc.eq_fundCircuit_of_subset hb.indep hs
      simp only [eliminationTerms,CircuitExpansion.equation,Sum.elim_inl,ite_eq_right he,
        ite_eq_left hy,ite_eq_right (hout (Or.inr hy)).2]
      rw [column_eq sig (h.auxiliary y hy) hk,← mul_assoc,← h.opposite y hy,
        mul_div_cancel₀ _ (show v y y ≠ 0 from h.pivot hy)]
    by_cases hb' : y ∈ B
    · simp [eliminationTerms,CircuitExpansion.equation,he,hy,hb']
    have hu : u y = 0 := by
      by_contra hn
      exact hy (((gap h hg).subset ⟨hn,hb'⟩).resolve_left he)
    simp [eliminationTerms,CircuitExpansion.equation,he,hy,hu]
  · rfl

omit h [NullRelation F] [Tract F] in
private theorem column_support (hb : M.IsBase B) (hz : z ∈ M.E \ B) :
    support (column M X B z) = M.fundCircuit z B := by
  obtain ⟨hu,hc⟩ := sig.spec (hb.fundCircuit_isCircuit hz.1 hz.2)
  have hn : IsSignature.representative X (M.fundCircuit z B) z ≠ 0 :=
    show z ∈ support _ from hc.symm ▸ M.mem_fundCircuit _ _
  ext i
  rw [mem_support,column_eq sig hu hc,div_ne_zero_iff, and_iff_left hn]
  exact Set.ext_iff.mp hc i

end ModularFamily

namespace ModularElimination
open ModularFamily
variable [Fintype E] (sig : IsSignature M.IsCircuit X) (hg : M.E = univ)
include sig hg

theorem of_expansion (he : CircuitExpansion M X m) : ModularElimination X m := by
  classical
  intro u v S z h hm
  have hr := residue sig h
  obtain ⟨B,hb,hs⟩ := hr.indep.exists_isBase_superset
  have hi := hr.eq_of_subset_indep (hb.indep.subset (inter_subset_left (t := circuitUnion u v S)))
    (subset_inter hs hr.subset) inter_subset_right
  have ht : insert z S ⊆ circuitUnion u v S :=
    (insert_subset_iff.mpr ⟨h.outstanding,h.common⟩).trans subset_union_left
  have hd : circuitUnion u v S \ B = insert z S := by
    rw [← sdiff_sdiff_cancel_left ht,hi]
    ext; simp
  have hp := gap h.toEliminationData hd
  have hz : z ∈ M.E \ B :=
    ⟨by simp [hg],(hp.symm.subset (mem_insert _ _)).2⟩
  refine ⟨fun i => u z * column M X B z i,
    sig.scale _ (normalized sig hb hz).1 (Units.mk0 _ h.outstanding),?_,?_⟩
  · intro i hi
    have hn : i ∉ support (column M X B z) := by
      rw [column_support sig hb hz]
      intro hk
      exact (hp.symm.subset (Or.inr hi)).2 ((M.fundCircuit_subset_insert z B hk).resolve_left
        (ne_of_mem_of_not_mem hi h.fresh))
    simp only [notMem_support.mp hn,mul_zero]
  intro i
  rw [terms h.toEliminationData sig hb hd (fun _ => rfl)]
  exact (CircuitExpansion.iff_equation sig hg).mp he B hb u h.primary
    (by rwa [hp,ncard_insert_of_notMem h.fresh]) i

theorem expansion (he : ModularElimination X m) : CircuitExpansion M X m := by
  classical
  apply (CircuitExpansion.iff_equation sig hg).mpr
  intro B hb u hu hm
  have hc := (sig.supports _).mp (mem_image_of_mem support hu)
  obtain ⟨z,hz,hzB⟩ := not_subset.mp (show ¬ support u ⊆ B from
    fun hs => hc.not_indep (hb.indep.subset hs))
  let S := (support u \ B) \ {z}
  let v := fun y i => (Tract.epsilon * u y) * column M X B y i
  have hp : insert z S = support u \ B := insert_sdiff_self_of_mem ⟨hz,hzB⟩
  have hy {y} (h : y ∈ S) : y ∈ M.E \ B := ⟨hc.subset_ground h.1.1,h.1.2⟩
  have hn {y} (h : y ∈ S) : Tract.epsilon * u y ≠ 0 :=
    mul_ne_zero Tract.epsilon_ne_zero h.1.1
  have hv {y} (h : y ∈ S) : support (v y) ⊆ insert y B := by
    intro i hi
    apply M.fundCircuit_subset_insert
    rw [← column_support sig hb (hy h)]
    exact fun hh => hi (by simp [v,hh])
  have a : EliminationData X u v S z := by
    refine ⟨hu,fun y h => sig.scale _ (normalized sig hb (hy h)).1 (Units.mk0 _ (hn h)),
      hz,?_,fun _ h => h.1.1,?_,?_⟩
    · exact fun y h hk => hzB ((hv h hk).resolve_left (Ne.symm h.2))
    · intro y h
      simp [v,(normalized sig hb (hy h)).2]
    exact fun y h i hi hne hk => hi.1.2 ((hv h hk).resolve_left hne)
  have hd : circuitUnion u v S \ B = insert z S := by
    rw [hp]
    refine Subset.antisymm ?_ (sdiff_subset_sdiff_left subset_union_left)
    rintro i ⟨hi,hiB⟩
    refine ⟨?_,hiB⟩
    rcases hi with hi|hi
    · exact hi
    obtain ⟨y,h,hi⟩ := mem_iUnion₂.mp hi
    exact ((hv h hi).resolve_right hiB).symm ▸ a.common h
  have hf : ModularFamily X u v S z := by
    refine ⟨a,?_⟩
    rw [supports_eq sig,← ncard_insert_of_notMem a.fresh]
    apply (height_iff_indep (cover sig hu a.auxiliary)
      ((insert_subset_iff.mpr ⟨hz,a.common⟩).trans subset_union_left) (span a sig)).mpr
    rw [← hd,sdiff_sdiff_right_self]
    exact hb.indep.subset inter_subset_right
  obtain ⟨w,hw,hzero,hnull⟩ := he hf (by rwa [← ncard_insert_of_notMem a.fresh,hp])
  have hs : support w ⊆ insert z B := by
    intro i hi
    by_cases hiB : i ∈ B
    · exact Or.inr hiB
    exact Or.inl ((hd.subset ⟨elimination_support hnull hi,hiB⟩).resolve_right
      (fun h => hi (hzero i h)))
  have hk := ((sig.supports _).mp (mem_image_of_mem support hw)).eq_fundCircuit_of_subset hb.indep hs
  have hw' (i) : w i = u z * column M X B z i := by
    rw [column_eq sig hw hk,elimination_eq hnull a.outside,mul_div_cancel₀ _ hz]
  intro i
  rw [← terms a sig hb hd hw']
  exact hnull i

/-- The family size includes the primary circuit, so the same strict
cutoff counts outside labels in the expansion. -/
theorem iff_expansion : ModularElimination X m ↔ CircuitExpansion M X m :=
  ⟨expansion sig hg,of_expansion sig hg⟩

end ModularElimination
end Applications.Matroid
