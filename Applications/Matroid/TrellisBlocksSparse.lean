import Applications.Matroid.TrellisHit

/-! # Multiple hits give backup columns and large dual distance -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Cloud.Sparse
open FieldPlucker SyndromeDecoder Module Submodule Planes
open scoped Classical

variable {n d N m : ℕ} {S T : Finset (Vec n)} {W : Space n}

def Hits (S : Finset (Vec n)) (W : Space n) (m : ℕ) :=
  ∀ U V : Space n, ¬ W ≤ U → ¬ W ≤ V →
    m ≤ (S.filter fun x => x ∉ U ∧ x ∉ V).card

theorem Hits.mono (h : Hits S W m) (hst : S ⊆ T) {j : ℕ} (hj : j ≤ m) :
    Hits T W j := fun U V hu hv =>
  hj.trans ((h U V hu hv).trans (Finset.card_le_card (Finset.filter_subset_filter _ hst)))

private theorem many (hr : Room W N d) (hd : 1 ≤ d)
    (hs : Clean S d) (hc : S.card + m * length n ≤ N) :
    ∃ T : Finset (Vec n), S ⊆ T ∧ T.card ≤ S.card + m * length n ∧ Clean T d ∧
      (∀ x ∈ T, x ∈ S ∨ x ∈ W) ∧ Hits T W m := by
  induction m with
  | zero =>
    exact ⟨S,by rfl,by simp,hs,fun _ h => Or.inl h,fun _ _ _ _ => Nat.zero_le _⟩
  | succ m ih =>
    rw [Nat.succ_mul] at hc ⊢
    obtain ⟨R,a,b,c,e,f⟩ := ih (by omega)
    obtain ⟨T,g,i,j,l,o⟩ := batch hr hd c (by omega)
    refine ⟨T,a.trans g,by omega,j,fun x hx => (l x hx).elim (e x) Or.inr,?_⟩
    intro U V hu hv
    obtain ⟨u,huw,hu⟩ := Set.not_subset.mp (show ¬ (W : Set _) ⊆ (U : Set (Vec n)) from hu)
    obtain ⟨v,hvw,hv⟩ := Set.not_subset.mp (show ¬ (W : Set _) ⊆ (V : Set (Vec n)) from hv)
    obtain ⟨L,hL,hU⟩ := exists_le_ker_of_notMem hu
    obtain ⟨M,hM,hV⟩ := exists_le_ker_of_notMem hv
    obtain ⟨x,hx,hxr,hxL,hxM⟩ := o (L,M) ⟨fun h => hL (h huw),fun h => hM (h hvw)⟩
    let P := fun x : Vec n => x ∉ U ∧ x ∉ V
    have lt : R.filter P ⊂ T.filter P := by
      refine ⟨Finset.filter_subset_filter _ g,fun h => hxr ?_⟩
      exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
        ⟨hx,fun he => hxL (hU he),fun he => hxM (hV he)⟩))).1
    exact lt_of_le_of_lt (f U V (fun h => hu (h huw)) (fun h => hv (h hvw)))
      (Finset.card_lt_card lt)

theorem assemble (X : Finset (Space n)) (hr : ∀ W ∈ X, Room W N d) (hd : 1 ≤ d)
    (hs : Clean S d) (hc : S.card + X.card * (m * length n) ≤ N) :
    ∃ T : Finset (Vec n), S ⊆ T ∧ T.card ≤ S.card + X.card * (m * length n) ∧ Clean T d ∧
      (∀ x ∈ T, x ∈ S ∨ ∃ W ∈ X, x ∈ W) ∧ ∀ W ∈ X, Hits T W m := by
  induction X using Finset.induction_on with
  | empty => exact ⟨S,by rfl,by simp,hs,fun _ h => Or.inl h,by simp⟩
  | @insert W X hw ih =>
    rw [Finset.card_insert_of_notMem hw,Nat.succ_mul] at hc ⊢
    obtain ⟨R,a,b,c,e,f⟩ := ih (fun Y h => hr Y (Finset.mem_insert_of_mem h)) (by omega)
    obtain ⟨T,g,i,j,l,o⟩ := many (m := m) (hr W (Finset.mem_insert_self _ _)) hd c (by omega)
    refine ⟨T,a.trans g,by omega,j,?_,?_⟩
    · intro x hx
      rcases l x hx with h|h
      · rcases e x h with h|⟨Y,hY,hy⟩
        · exact Or.inl h
        exact Or.inr ⟨Y,Finset.mem_insert_of_mem hY,hy⟩
      exact Or.inr ⟨W,Finset.mem_insert_self _ _,h⟩
    intro Y hY
    rcases Finset.mem_insert.mp hY with rfl|h
    · exact o
    exact (f Y h).mono g le_rfl

theorem Hits.embed (h : Hits S W m) {U V : Space n} (hu : ¬ W ≤ U) (hv : ¬ W ≤ V) :
    ∃ f : Fin m ↪ S, ∀ i, col S (f i) ∉ U ∧ col S (f i) ∉ V := by
  let R := S.filter fun x => x ∉ U ∧ x ∉ V
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card R by
      rw [Fintype.card_fin,Fintype.card_coe]; exact h U V hu hv)
  let g : R ↪ S := ⟨fun x => ⟨x.val,(Finset.mem_filter.mp x.property).1⟩,
    fun _ _ he => Subtype.ext (Subtype.mk.inj he)⟩
  exact ⟨f.trans g,fun i => (Finset.mem_filter.mp (f i).property).2⟩

theorem Hits.forces (h : Hits S W m) (hm : 0 < m) :
    ∀ U V : Space n, Set.range (col S) ⊆ (U : Set _) ∪ V → W ≤ U ∨ W ≤ V := by
  intro U V hc
  by_contra! hn
  obtain ⟨f,hf⟩ := h.embed hn.1 hn.2
  obtain ⟨hu,hv⟩ := hf ⟨0,hm⟩
  exact hv ((hc ⟨_,rfl⟩).resolve_left hu)

def Covered (S : Finset (Vec n)) (d : ℕ) :=
  ∀ x : S, ∃ W : Space n, col S x ∈ W ∧ Hits S W d

theorem Covered.backup (h : Covered S d) (hd : 2 ≤ d) : Backup (col S) := by
  intro U x hx
  obtain ⟨W,hw,hh⟩ := h x
  by_contra hn
  obtain ⟨f,hf⟩ := hh.embed (fun h => hx (h hw)) (fun h => hn (h hw))
  have same (i : Fin d) : f i = x := by
    by_contra he
    exact (hf i).2 (subset_span ⟨f i,⟨he,(hf i).1⟩,rfl⟩)
  exact absurd (congrArg Fin.val (f.injective
    ((same ⟨0,by omega⟩).trans (same ⟨1,by omega⟩).symm))) (by simp)

theorem Covered.dual (h : Covered S d) {w : S → Bit}
    (hw : w ∈ codeDual (dependencySpace (col S))) (hn : w ≠ 0) :
    d ≤ (Function.support w).ncard := by
  rw [← rowSpace_orthogonal,codeDual_twice] at hw
  obtain ⟨L,hL⟩ := (mem_rowSpace_iff_linear _ _).mp hw
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  obtain ⟨W,hw,hh⟩ := h x
  have hk : ¬ W ≤ L.ker := fun h => hx (by rw [← hL]; exact h hw)
  obtain ⟨f,hf⟩ := hh.embed hk hk
  have ht : Set.range f ⊆ Function.support w := by
    rintro _ ⟨i,rfl⟩
    change w (f i) ≠ 0
    rw [← hL]
    exact (hf i).1
  have he := Set.ncard_le_ncard ht
  rw [Set.ncard_range_of_injective f.injective] at he
  simpa using he

end Applications.Matroid.TrellisOrder.Cloud.Sparse
