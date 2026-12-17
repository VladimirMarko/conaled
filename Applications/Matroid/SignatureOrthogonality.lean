import Applications.Matroid.CircuitVectors

/-! # Bounded Plücker relations and circuit–cocircuit orthogonality -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Coefficients Set Function
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [Fintype E] {r s : ℕ}

/-- Orthogonality tested only on pairs meeting in at most m labels.
The second factor uses the identity involution. -/
def OrthogonalUpTo (X Y : Set (E → F)) (m : ℕ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, (support x ∩ support y).ncard ≤ m → NullFamily (fun e ↦ x e * y e)

namespace PluckerCoordinates
open SignedComplement
variable {p : PluckerCoordinates F E (r+1)}
  (a : (Fin (r+1) ⊕ Fin (s+1)) ≃ E) (d : (Fin (r+2) ⊕ Fin s) ≃ E)

theorem null_tail_product_iff (y : Fin r → E) :
    NullFamily (fun f ↦ (p.signedComplement a).tailVector (d ∘ Sum.inr) f * p.tailVector y f) ↔
      NullFamily (p.relationTerms (d ∘ Sum.inl) y) := by
  obtain ⟨u,hu⟩ := p.tail_product a d y
  rw [← nullFamily_reindex d,hu,← nullFamily_pad (J := Fin s) (p.relationTerms _ _)]
  simpa only [NullFamily,Multiset.map_map,comp_def] using Tract.scale_iff u
    (Finset.univ.val.map (Sum.elim (p.relationTerms (d ∘ Sum.inl) y) (fun _ : Fin s ↦ 0)))

private theorem null_of_overlap {m : ℕ}
    (h : OrthogonalUpTo (p.circuitVectors a) p.cocircuitVectors m)
    (x : Fin (r+2) → E) (y : Fin r → E) (hx : Injective x)
    (hm : (p.termSupport x y).ncard ≤ m) : NullFamily (p.relationTerms x y) := by
  obtain ⟨b,rfl⟩ := complete_left ((shift (r+1) s).trans a) hx
  rw [← null_tail_product_iff a]
  by_cases hn : ∃ z, (p.signedComplement a).tailVector (b ∘ Sum.inr) z ≠ 0
  case neg =>
    push Not at hn
    simp [hn]
  by_cases hk : ∃ z, p.tailVector y z ≠ 0
  case neg =>
    push Not at hk
    simp [hk]
  obtain ⟨_,hz⟩ := hn
  obtain ⟨_,hw⟩ := hk
  apply h _ (tailVector_mem hz) _ (tailVector_mem hw)
  refine (ncard_le_ncard ?_).trans hm
  intro f hf
  have hf' : f ∈ range (b ∘ Sum.inl) := by
    rw [range_left]
    exact fun h' ↦ hf.1 (tailVector_zero _ h')
  obtain ⟨i,rfl⟩ := hf'
  refine ⟨i,?_,rfl⟩
  obtain ⟨u,hu⟩ := p.tail_product a b y
  have he := congrFun hu (Sum.inl i)
  have hn' := mul_ne_zero hf.1 hf.2
  exact right_ne_zero_of_mul (show u.val * p.relationTerms (b ∘ Sum.inl) y i ≠ 0 from
    fun hz' ↦ hn' (he.trans hz'))

private theorem of_orthogonal {m : ℕ}
    (h : OrthogonalUpTo (p.circuitVectors a) p.cocircuitVectors m) : p.Bounded m := by
  apply (p.bounded_iff_injective _).mpr
  intro x y hx _ _ hm
  exact null_of_overlap a h x y hx ((ncard_le_ncard (p.termSupport_subset_sdiff x y)).trans hm)

private theorem compatible_tails (hp : p.Weak) {C K : Set E}
    (hc : (p.native hp).IsCircuit C) (hk : (p.native hp).IsCocircuit K)
    (hn : (C ∩ K).Nonempty) :
    ∃ (b : (Fin (r+2) ⊕ Fin s) ≃ E) (y : Fin r → E),
      range (b ∘ Sum.inl) \ range y = C ∩ K ∧
      support ((p.signedComplement a).tailVector (b ∘ Sum.inr)) = C ∧
      support (p.tailVector y) = K := by
  obtain ⟨z,hz⟩ := hn
  obtain ⟨B,D,hB,hD,hzB,hzD,hC,hK,he⟩ := compatible_bases hc hk hz
  obtain ⟨t,rfl,ht⟩ := (p.native_isBase hp _).mp hB
  obtain ⟨v,rfl,hv⟩ := (p.native_isBase hp _).mp hD
  obtain ⟨i,rfl⟩ := hzD
  let y := v ∘ i.succAbove
  have hy : range y = range v \ {v i} := range_delete (p.injective_of_ne_zero hv) i
  have hD' : insert (v i) (range y) = range v := by
    rw [hy,insert_sdiff_self_of_mem (mem_range_self i)]
  have hi := Fin.cons_injective_of_injective hzB (p.injective_of_ne_zero ht)
  obtain ⟨b,hb⟩ := complete_left ((shift (r+1) s).trans a) hi
  have hb' : insert (v i) (range (b ∘ Sum.inr)) = (range t)ᶜ := by
    have h := range_left b
    rw [hb,Fin.range_cons] at h
    rw [← compl_compl (range (b ∘ Sum.inr)),← h]
    ext e
    simp
    grind
  have hu : (p.signedComplement a).tailVector (b ∘ Sum.inr) (v i) ≠ 0 := by
    rw [tailVector,← isBase_range,Fin.range_cons,hb',signedComplement_isBase,compl_compl,
      isBase_range]
    exact ht
  have hw : p.tailVector y (v i) ≠ 0 := by
    rw [tailVector,← isBase_range,Fin.range_cons,hD',isBase_range]
    exact hv
  refine ⟨b,y,by rw [hb,Fin.range_cons,hy,he],?_,by rw [tailVector_support hp hw,hD',hK]⟩
  rw [tailVector_support (hp.signedComplement a) hu,hb',native_signedComplement,
    _root_.Matroid.fundCocircuit,_root_.Matroid.dual_dual,native_ground,
    show univ \ (range t)ᶜ = range t by simp]
  exact hC.symm

private theorem null_scaled_product {x y : E → F} (u v : Fˣ)
    (h : NullFamily (fun e ↦ x e * y e)) :
    NullFamily (fun e ↦ u.val * x e * (v.val * y e)) := by
  simpa only [NullFamily,Multiset.map_map,comp_def,Units.val_mul,mul_mul_mul_comm (u : F) _
    (v : F)] using Tract.scale (u * v) h

private theorem orthogonal_of_bounded (hp : p.Weak) {m : ℕ} (hm : p.Bounded m) :
    OrthogonalUpTo (p.circuitVectors a) p.cocircuitVectors m := by
  intro x hx y hy hxy
  by_cases hn : (support x ∩ support y).Nonempty
  case neg =>
    have hz : (fun e ↦ x e * y e) = fun _ ↦ 0 := by
      funext e
      by_contra he
      exact hn ⟨e,(mul_ne_zero_iff.mp he)⟩
    rw [hz]
    exact nullFamily_zero
  have hc := (p.circuitVectors_support a hp _).mp ⟨x,hx,rfl⟩
  have hk := (cocircuitVectors_support hp _).mp ⟨y,hy,rfl⟩
  obtain ⟨b,t,hd,hs,hs'⟩ := compatible_tails a hp hc hk hn
  obtain ⟨e,he,he'⟩ := hn
  have hu : (p.signedComplement a).tailVector (b ∘ Sum.inr) e ≠ 0 :=
    show e ∈ support _ from hs.symm ▸ he
  have hv : p.tailVector t e ≠ 0 := show e ∈ support _ from hs'.symm ▸ he'
  obtain ⟨u,hx'⟩ := cocircuit_proportional (hp.signedComplement a) hx (tailVector_mem hu) hs.symm
  obtain ⟨v,hy'⟩ := cocircuit_proportional hp hy (tailVector_mem hv) hs'.symm
  have h := (null_tail_product_iff a b t).mpr (hm _ _ (hd ▸ hxy))
  rw [hx',hy']
  exact null_scaled_product u v h

/-- Weak coordinates permit testing the number of contributing labels
instead of the entire indexing difference. Repeated long tuples are
automatically null even when the label set forgets multiplicity. -/
theorem bounded_iff_termSupport (hp : p.Weak) (m : ℕ) :
    p.Bounded m ↔ ∀ x y, (p.termSupport x y).ncard ≤ m → NullFamily (p.relationTerms x y) := by
  constructor
  · intro hm x y h
    by_cases hx : Injective x
    case neg => exact p.null_of_repeated_long hx y
    have hl := Fintype.card_le_of_injective x hx
    rw [Fintype.card_fin] at hl
    let a : (Fin (r+1) ⊕ Fin (Fintype.card E - (r+2) + 1)) ≃ E :=
      Fintype.equivOfCardEq (by simp; omega)
    exact null_of_overlap a (orthogonal_of_bounded a hp hm) x y hx h
  exact fun h x y hm ↦ h x y ((ncard_le_ncard (p.termSupport_subset_sdiff x y)).trans hm)

variable {p : PluckerCoordinates F E r} (a : (Fin r ⊕ Fin s) ≃ E)

/-- Recover bounded relations without first assuming weak coordinates. -/
theorem bounded_of_orthogonal {m : ℕ}
    (ho : OrthogonalUpTo (p.circuitVectors a) p.cocircuitVectors m) : p.Bounded m := by
  cases r with
  | zero => trivial
  | succ r =>
    cases s with
    | zero => exact (p.signedComplement_bounded_iff a m).mp trivial
    | succ s => exact of_orthogonal a ho

/-- For weak coordinates every indexing cutoff agrees with the same
cutoff on overlaps of circuit and cocircuit vectors. -/
theorem bounded_iff_orthogonal (hp : p.Weak) (m : ℕ) :
    p.Bounded m ↔ OrthogonalUpTo (p.circuitVectors a) p.cocircuitVectors m := by
  refine ⟨?_,bounded_of_orthogonal a⟩
  cases r with
  | zero =>
    rintro _ _ _ _ ⟨_,_,i,_⟩
    exact Fin.elim0 i
  | succ r =>
    cases s with
    | zero =>
      rintro _ _ ⟨_,_,i,_⟩
      exact Fin.elim0 i
    | succ s => exact orthogonal_of_bounded a hp

/-- Unit saturation after changing coefficients preserves the cutoff
because a tract homomorphism preserves and reflects zero. -/
theorem orthogonal_map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (g : Hom F G) {m : ℕ} (h : OrthogonalUpTo (p.circuitVectors a) p.cocircuitVectors m) :
    OrthogonalUpTo ((p.map g).circuitVectors a) (p.map g).cocircuitVectors m := by
  intro x hx y hy hxy
  obtain ⟨b,hb,u,rfl⟩ := (p.circuitVectors_map a g x).mp hx
  obtain ⟨c,hc,v,rfl⟩ := (p.cocircuitVectors_map g y).mp hy
  have hs (w : Gˣ) (t : E → F) : support (fun e ↦ w.val * g (t e)) = support t := by
    ext
    simp [mem_support]
  rw [hs,hs] at hxy
  apply null_scaled_product u v (x := g ∘ b) (y := g ∘ c)
  simpa only [comp_def,Hom.map_mul] using g.map_family (h b hb c hc hxy)

theorem weak_orthogonal (hp : p.Weak) :
    OrthogonalUpTo (p.circuitVectors a) p.cocircuitVectors 3 :=
  (bounded_iff_orthogonal a hp 3).mp (p.bounded_three_iff.mpr hp.2)

theorem strong_iff_orthogonal (hp : p.Weak) :
    p.Strong ↔ ∀ x ∈ p.circuitVectors a, ∀ y ∈ p.cocircuitVectors, NullFamily (fun e ↦ x e * y e) := by
  constructor
  · intro h x hx y hy
    exact (bounded_iff_orthogonal a hp _).mp (h.bounded _) x hx y hy le_rfl
  intro h
  exact p.bounded_rank_succ_iff.mp ((bounded_iff_orthogonal a hp _).mpr
    fun x hx y hy _ ↦ h x hx y hy)

end PluckerCoordinates
end Applications.Matroid
