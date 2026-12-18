import Applications.Matroid.SyndromeScores
import Applications.Matroid.TrellisPrices
import Applications.Matroid.TrellisCap

/-! # Optimizing sequential pruned convolution over coordinate orders

The peak counts live syndromes, including both endpoints. Each nonterminal
state tries both labels before pruning. Search and physical storage costs
are outside these counts. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open FieldPlucker FieldPlucker.CodeTrellis SyndromeDecoder
variable {E : Type*} [Fintype E] {r w k : ℕ} (v : E → Fin r → Bit) (fee : E → Bit → ℤ)

def livePeak (p : E ≃ Fin (Fintype.card E)) :=
  Finset.univ.sup fun i => (layerSupport v fee p.symm i).ncard

def trials (p : E ≃ Fin (Fintype.card E)) :=
  ∑ j : Fin (Fintype.card E), 2 * (layerSupport v fee p.symm j.castSucc).ncard

theorem same_product (p q : E ≃ Fin (Fintype.card E)) :
    score v fee (List.ofFn p.symm) = score v fee (List.ofFn q.symm) := by
  have hd (e : E ≃ Fin (Fintype.card E)) := List.nodup_ofFn.mpr e.symm.injective
  refine score_perm v fee (hd p) ((List.perm_ext_iff_of_nodup (hd p) (hd q)).mpr fun x => ?_)
  exact iff_of_true (List.mem_ofFn.mpr (p.symm.surjective x))
    (List.mem_ofFn.mpr (q.symm.surjective x))

private theorem support_rank (p : E ≃ Fin (Fintype.card E)) (i : Fin (Fintype.card E + 1)) :
    (layerSupport v fee p.symm i).ncard = rankAt p.symm (dependencySpace v) i := by
  rw [live_count,rank_state,state_count,show Nat.card Bit = 2 by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 2]

theorem livePeak_eq (p : E ≃ Fin (Fintype.card E)) :
    livePeak v fee p = 2 ^ orderWidth p.symm (dependencySpace v) := by
  rw [← rankPeak_eq,rankPeak,livePeak]
  exact congrArg Finset.univ.sup (funext (support_rank v fee p))

theorem trials_work (p : E ≃ Fin (Fintype.card E)) : trials v fee p = work v p := by
  rw [work_rank,rankSum,Finset.mul_sum,trials]
  simp_rw [support_rank]

theorem trials_vertices (p : E ≃ Fin (Fintype.card E)) :
    trials v fee p = 2 * (vertices p.symm (dependencySpace v) - 1) :=
  (trials_work v fee p).trans (work_vertices v p)

theorem trials_tests (p layout : E ≃ Fin (Fintype.card E)) :
    trials v fee p = tests layout v fee (List.ofFn p.symm) := by
  rw [trials_work,tests_work]

theorem fits_live (p : E ≃ Fin (Fintype.card E)) : livePeak v fee p ≤ 2^w ↔ orderWidth p.symm (dependencySpace v) ≤ w := by
  rw [livePeak_eq,Nat.pow_le_pow_iff_right (by decide : 1 < 2)]

section Selector
variable [DecidableEq E] (layout : E ≃ Fin (Fintype.card E)) {search : Objective → SubsetOrder.Entry E}
  (hs : ExactSearch layout v search)
include hs

theorem no_order : chooseAt layout search w = none ↔ ¬ ∃ p, livePeak v fee p ≤ 2^w := by
  rw [chooseAt_none layout v hs]
  simp_rw [fits_live]
  exact not_congr ⟨fun ⟨e,h⟩ => ⟨e.symm,h⟩,fun ⟨p,h⟩ => ⟨p.symm,h⟩⟩

/-- The selected permutation minimizes bit trials under the support cap.
Its decoded word attains the original product's zero-syndrome value. -/
theorem selected {a : SubsetOrder.Entry E} (h : chooseAt layout search w = some a) :
    ∃ p : E ≃ Fin (Fintype.card E), List.ofFn p.symm = a.order ∧
      Minimizes (livePeak v fee) (trials v fee) (2^w) p ∧ trials v fee p = a.value ∧
      let u := (decode layout v fee a.order).get ∘ layout
      u ∈ dependencySpace v ∧ score v fee (List.ofFn layout.symm) 0 = ↑(∑ e, fee e (u e)) := by
  obtain ⟨⟨e,he,hw⟩,ht,hm⟩ := chooseAt_some layout v fee hs h
  have eq : trials v fee e.symm = a.value := by rw [trials_tests v fee _ layout,Equiv.symm_symm,he,ht]
  refine ⟨e.symm,he,⟨(fits_live v fee _).mpr hw,fun q hq => ?_⟩,eq,?_⟩
  · rw [eq,trials_tests v fee _ layout]
    exact hm q.symm ((fits_live v fee _).mp hq)
  rw [same_product v fee layout e.symm,← he]
  exact witness layout v fee (List.nodup_ofFn.mpr e.injective) (fun x => List.mem_ofFn.mpr (e.surjective x))

end Selector

theorem Gap.evaluation {v : E → Fin r → Bit} (g : Gap v w k) (cost : E → Bit → ℤ) :
    DoubledGap (livePeak v cost) (trials v cost) (2^w) k := by
  have lo (p : E ≃ Fin (Fintype.card E)) (b : ℕ) :
      Minimizes (livePeak v cost) (trials v cost) (2^b) p ↔ BestAt v b p := by
    unfold Minimizes BestAt
    simp_rw [fits_live,trials_work]
  have hi : 2 * 2^w = 2^(w+1) := by rw [pow_succ,mul_comm]
  obtain ⟨p,hp⟩ := g.lower
  obtain ⟨q,hq⟩ := g.upper
  refine ⟨?_,⟨p,(lo _ _).mpr hp⟩,⟨q,hi.symm ▸ (lo _ _).mpr hq⟩,?_⟩
  · obtain ⟨u,hu⟩ := g.minimum.1
    refine ⟨⟨u,(livePeak_eq v cost u).trans (congrArg (2^·) hu)⟩,?_⟩
    rintro _ ⟨u,rfl⟩
    rw [livePeak_eq]
    exact Nat.pow_le_pow_right (by decide) (g.minimum.2 ⟨u,rfl⟩)
  intro x y hx hy
  rw [hi] at hy
  rw [trials_tests v cost _ x,trials_tests v cost x x]
  exact (g.ratio _ _ ((lo _ _).mp hx) ((lo _ _).mp hy)).2 x cost

end Applications.Matroid.TrellisOrder
