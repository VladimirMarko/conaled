import Applications.Matroid.TrellisCloudCount

/-! # Placing low-rank families at the ends of a trellis order -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open FieldPlucker Module Submodule Set
open scoped Classical

variable {E k : Type*} [Field k] [Fintype E] {r d : ℕ} (v : E → Fin r → k)

private theorem by_priority (f : E → ℕ) :
    ∃ p : E ≃ Fin (Fintype.card E), ∀ x y, (p x).val ≤ (p y).val → f x ≤ f y := by
  let g (x : E) := toLex (f x,Fintype.equivFin E x)
  have hi : Function.Injective g := fun x y h =>
    (Fintype.equivFin E).injective (congrArg Prod.snd (toLex.injective h))
  let _ := LinearOrder.lift' g hi
  let p := (Fintype.orderIsoFinOfCardEq E rfl).symm
  refine ⟨p.toEquiv,fun x y h => ?_⟩
  exact Prod.Lex.monotone_fst (g x) (g y) (p.le_iff_le.mp h)

theorem two_ends_peak {U W : Submodule k (Fin r → k)}
    (hu : finrank k U ≤ d) (hw : finrank k W ≤ d)
    (hc : ∀ x, v x ∈ U ∨ v x ∈ W) :
    ∃ p : E ≃ Fin (Fintype.card E), price (dependencySpace v) .peak (List.ofFn p.symm) ≤ d := by
  obtain ⟨p,hp⟩ := by_priority fun x => if v x ∈ U then 0 else 1
  refine ⟨p,(peak_iff _ _ _).mpr ?_⟩
  intro i _
  by_cases h : ∀ x ∈ prior p i, v x ∈ U
  · have hl : leftSpan v p i ≤ U := span_le.mpr (image_subset_iff.mpr h)
    exact (cut_bounds v p i).1.trans ((Submodule.finrank_mono hl).trans hu)
  push Not at h
  obtain ⟨x,hx,hxu⟩ := h
  have hr : rightSpan v p i ≤ W := by
    apply span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    refine (hc y).resolve_left fun he => ?_
    have ht := hp x y (le_trans (le_of_lt hx) (not_lt.mp hy))
    simp [hxu,he] at ht
  exact (cut_bounds v p i).2.trans ((Submodule.finrank_mono hr).trans hw)

/-- At most the exceptional labels pay the ambient charge in this bound.
Overlap between the low-rank sets is allowed. -/
theorem two_ends_work {U W : Submodule k (Fin r → k)}
    (hu : finrank k U ≤ d) (hw : finrank k W ≤ d) (S : Set E)
    (hc : ∀ x, v x ∈ U ∨ v x ∈ W ∨ x ∈ S) :
    ∃ p : E ≃ Fin (Fintype.card E),
      work v p ≤ Fintype.card E * (2 * 2^d) + S.ncard * (2 * 2^r) := by
  let f (x : E) := if v x ∈ U then 0 else if v x ∈ W then 2 else 1
  obtain ⟨p,hp⟩ := by_priority f
  have bound (x : E) : atCut v p (p x).val ≤ r := by
    apply (cut_bounds _ _ _).1.trans
    exact (Submodule.finrank_le _).trans_eq (by rw [finrank_pi,Fintype.card_fin])
  have low (x : E) (hx : x ∉ S) : atCut v p (p x).val ≤ d := by
    by_cases ha : v x ∈ U
    · have hl : leftSpan v p (p x).val ≤ U := by
        apply span_le.mpr
        rintro _ ⟨y,hy,rfl⟩
        by_contra hn
        change v y ∉ U at hn
        have ht := hp y x (le_of_lt hy)
        simp [f,ha,hn] at ht
        split at ht <;> omega
      exact (cut_bounds _ _ _).1.trans ((Submodule.finrank_mono hl).trans hu)
    have hb := ((hc x).resolve_left ha).resolve_right hx
    have hr : rightSpan v p (p x).val ≤ W := by
      apply span_le.mpr
      rintro _ ⟨y,hy,rfl⟩
      by_contra hn
      change v y ∉ W at hn
      have ht := hp x y (not_lt.mp hy)
      simp [f,ha,hb,hn] at ht
      split at ht <;> omega
    exact (cut_bounds _ _ _).2.trans ((Submodule.finrank_mono hr).trans hw)
  refine ⟨p,?_⟩
  rw [work_labels]
  calc
    _ ≤ ∑ x : E, (2 * 2^d + if x ∈ S then 2 * 2^r else 0) := by
      apply Finset.sum_le_sum
      intro x _
      split
      · exact le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (bound x)))
      next hx =>
        rw [add_zero]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (low x hx))
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,Finset.sum_const,
        Finset.card_univ,smul_eq_mul,smul_eq_mul,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
        Fintype.card_subtype]

namespace Cloud
open SyndromeDecoder Planes

variable (s t : ℕ)

def front : Space (s+s) :=
  span Bit (range fun i : Fin s => axis (s+s) (Fin.castAdd s i)) ⊔ Bit ∙ last (s+s)

def back : Space (s+s) :=
  span Bit (range fun i : Fin s => axis (s+s) (Fin.natAdd s i))

theorem rank_front (hs : 0 < s) : finrank Bit (front s) ≤ s+1 := by
  let a := fun i : Fin s => axis (s+s) (Fin.castAdd s i)
  have ha : finrank Bit (span Bit (range a)) ≤ s :=
    (finrank_range_le_card a).trans_eq (Fintype.card_fin _)
  have he := finrank_sup_add_finrank_inf_eq (span Bit (range a)) (Bit ∙ last (s+s))
  rw [finrank_span_singleton (last_ne (by omega))] at he
  change finrank Bit ↥(span Bit (range a) ⊔ Bit ∙ last (s+s)) ≤ s+1
  omega

theorem rank_back : finrank Bit (back s) ≤ s :=
  (finrank_range_le_card (fun i : Fin s => axis (s+s) (Fin.natAdd s i))).trans_eq (Fintype.card_fin _)

theorem place_axis (i : Fin (s+s)) :
    through t (axis (s+s) i) ≤ hull t (front s) ∨
    through t (axis (s+s) i) ≤ hull t (back s) := by
  obtain ⟨x|y,rfl⟩ := (finSumFinEquiv (m := s) (n := s)).surjective i
  · exact Or.inl (through_le _ (mem_sup_left (subset_span ⟨x,rfl⟩)))
  exact Or.inr (through_le _ (subset_span ⟨y,rfl⟩))

theorem place_last : through t (last (s+s)) ≤ hull t (front s) :=
  through_le _ (mem_sup_right (mem_span_singleton_self _))

theorem narrow_order (r : ℕ) :
    ∃ p : Label r t ≃ Fin (Fintype.card (Label r t)),
      price (dependencySpace (column r t)) .peak (List.ofFn p.symm) ≤ r+t := by
  apply two_ends_peak _ (U := hull t (A r)) (W := hull t (B r))
  · rw [rank_hull,rank_A]
  · rw [rank_hull,rank_B]
  intro x
  rcases x.property.1 with ((ha|hb)|hc)|hd
  · exact Or.inl (base_le _ _ ha)
  · exact Or.inr (base_le _ _ hb)
  · exact Or.inr (through_le _ (last_in r) hc)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hd
  exact Or.inl (through_le _ (axis_mem r i) hi)

theorem wide_order (hs : 0 < s) :
    ∃ p : Label (s+s) t ≃ Fin (Fintype.card (Label (s+s) t)),
      work (column (s+s) t) p ≤
      (2^(s+s+1) + (s+s+1) * 2^(1+t)) * (2 * 2^(s+1+t)) + 2^(s+s+1) * (2 * 2^(s+s+t+1)) := by
  let S := {x : Label (s+s) t | column (s+s) t x ∈ middle (s+s) t}
  have hc : S.ncard ≤ 2^(s+s+1) :=
    (ncard_le_ncard_of_injOn (column (s+s) t) (fun _ h => h)
      (fun _ _ _ _ h => Subtype.ext h)).trans middle_card
  have hf : finrank Bit (hull t (front s)) ≤ s+1+t := by
    rw [rank_hull]
    exact Nat.add_le_add_right (rank_front s hs) _
  have hb : finrank Bit (hull t (back s)) ≤ s+1+t := by
    rw [rank_hull]
    have := rank_back s
    omega
  obtain ⟨p,hp⟩ := two_ends_work (column (s+s) t) hf hb S (by
    intro x
    rcases x.property.1 with (h|h)|h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (place_last s t h)
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rcases place_axis s t i with ha|ha
    · exact Or.inl (ha hi)
    exact Or.inr (Or.inl (ha hi)))
  exact ⟨p,hp.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (label_card (by omega)))
    (Nat.mul_le_mul_right _ hc))⟩

end Cloud
end Applications.Matroid.TrellisOrder
