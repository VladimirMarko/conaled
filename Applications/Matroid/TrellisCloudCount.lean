import Applications.Matroid.TrellisCloudRank
import Mathlib.Data.Set.Card.Arithmetic

/-! # Distinct nonzero labels and the number missed by two proper subspaces -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Cloud
open SyndromeDecoder Module Submodule Set Planes
open scoped Classical

variable (r t : ℕ)

def middle : Set (Vec (r+t)) := (base t (A r) : Set _) ∪ base t (B r)

def points : Set (Vec (r+t)) :=
  (middle r t ∪ (through t (last r) : Set _) ∪
    ⋃ i, (through t (axis r i) : Set (Vec (r+t)))) \ {0}

abbrev Label := ↥(points r t)

def column : Label r t → Vec (r+t) := Subtype.val

theorem support : range (column r t) = points r t := Subtype.range_val
theorem column_ne (x : Label r t) : column r t x ≠ 0 := x.property.2

variable {r t}

theorem axis_ne (i : Fin r) : axis r i ≠ 0 :=
  fun h => axis_out _ i (h ▸ (B r).zero_mem)

theorem last_ne (hr : 0 < r) : last r ≠ 0 :=
  fun h => last_out r hr (h ▸ (A r).zero_mem)

theorem card_space (W : Space r) : (W : Set (Vec r)).ncard = 2^finrank Bit W := by
  rw [← Nat.card_coe_set_eq,Module.natCard_eq_pow_finrank (K := Bit),
    show Nat.card Bit = 2 by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2]
  rfl

theorem middle_card : (middle r t).ncard ≤ 2^(r+1) := by
  refine (ncard_union_le _ _).trans ?_
  rw [card_space,card_space,rank_base,rank_base,rank_A,rank_B,pow_succ]
  omega

theorem label_card (hr : 0 < r) :
    Fintype.card (Label r t) ≤ 2^(r+1) + (r+1) * 2^(1+t) := by
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have h := ncard_iUnion_le_of_fintype (fun i => (through t (axis r i) : Set (Vec (r+t))))
  simp only [card_space,rank_through t (axis_ne _),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at h
  refine (ncard_le_ncard sdiff_subset).trans ((ncard_union_le _ _).trans
    ((Nat.add_le_add ((ncard_union_le _ _).trans (Nat.add_le_add_right middle_card _)) h).trans ?_))
  rw [card_space,rank_through t (last_ne hr)]
  exact le_of_eq (by ring)

private theorem supported {W : Space (r+t)}
    (h : (W : Set (Vec (r+t))) ⊆ middle r t ∪ (through t (last r) : Set _) ∪
      ⋃ i, (through t (axis r i) : Set (Vec (r+t)))) :
    ∀ z ∈ W, z ≠ 0 → z ∈ range (column r t) :=
  fun z hz hn => by rw [support]; exact ⟨h hz,hn⟩

theorem thick (hr : 3 ≤ r) (ht : 2 ≤ t) : Thick (column r t) := by
  intro x
  rcases x.property.1 with ((ha|hb)|hc)|hd
  · exact ⟨base t (A r),by rw [rank_base,rank_A]; exact hr,ha,
      supported (fun _ h => Or.inl (Or.inl (Or.inl h)))⟩
  · exact ⟨base t (B r),by rw [rank_base,rank_B]; exact hr,hb,
      supported (fun _ h => Or.inl (Or.inl (Or.inr h)))⟩
  · exact ⟨through t (last r),by rw [rank_through _ (last_ne (by omega))]; omega,hc,
      supported (fun _ h => Or.inl (Or.inr h))⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hd
  exact ⟨through t (axis r i),by rw [rank_through _ (axis_ne _)]; omega,hi,
    supported (fun _ h => Or.inr (mem_iUnion.mpr ⟨i,h⟩))⟩

theorem force_of_support {E : Type*} {v : E → Vec r} {W : Space r}
    (h : ∀ z ∈ W, z ≠ 0 → z ∈ range v) :
    ∀ U V : Space r, range v ⊆ (U : Set _) ∪ V → W ≤ U ∨ W ≤ V := by
  intro U V hc
  apply AddSubgroupClass.subset_union.mp
  intro x hx
  by_cases he : x = 0
  · exact Or.inl (he ▸ U.zero_mem)
  exact hc (h _ hx he)

theorem localCover : LocalCover r t (column r t) where
  a := force_of_support (supported (fun _ h => Or.inl (Or.inl (Or.inl h))))
  b := force_of_support (supported (fun _ h => Or.inl (Or.inl (Or.inr h))))
  axes i := force_of_support (supported (fun _ h => Or.inr (mem_iUnion.mpr ⟨i,h⟩)))
  endAxis := force_of_support (supported (fun _ h => Or.inl (Or.inr h)))

/-- Two proper restrictions on W leave at least a quarter of the vectors.
Translate the common kernel through a point avoiding both. -/
theorem outside_pair {W U V : Space r} (hu : ¬ W ≤ U) (hv : ¬ W ≤ V) :
    2^(finrank Bit W - 2) ≤ {z : Vec r | z ∈ W ∧ z ∉ U ∧ z ∉ V}.ncard := by
  obtain ⟨x,hx,h⟩ := not_subset.mp (show ¬ (W : Set (Vec r)) ⊆ (U : Set _) ∪ V from
    fun h => (AddSubgroupClass.subset_union.mp h).elim hu hv)
  obtain ⟨L,hl,hU⟩ := exists_le_ker_of_notMem (show x ∉ U from fun hx => h (Or.inl hx))
  obtain ⟨R,hr,hV⟩ := exists_le_ker_of_notMem (show x ∉ V from fun hx => h (Or.inr hx))
  let D := W ⊓ L.ker ⊓ R.ker
  have hd : finrank Bit W - 2 ≤ finrank Bit D := by
    have hL := kernel_loss L W
    have hR := kernel_loss R (W ⊓ L.ker)
    unfold D
    omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans ?_
  rw [← card_space]
  apply ncard_le_ncard_of_injOn (x + ·) _ (fun _ _ _ _ he => add_left_cancel he)
  intro z hz
  refine ⟨W.add_mem hx hz.1.1,fun he => hl ?_,fun he => hr ?_⟩
  · simpa only [map_add,LinearMap.mem_ker.mp hz.1.2,add_zero] using LinearMap.mem_ker.mp (hU he)
  simpa only [map_add,LinearMap.mem_ker.mp hz.2,add_zero] using LinearMap.mem_ker.mp (hV he)

theorem spread (hr : 0 < r) :
    Spread (column r t) (hull t (A r)) (hull t (B r)) (2^(t-1)) := by
  intro U hu
  obtain ⟨i,hi⟩ := not_forall.mp (fun ha => hu (generated hr ha))
  have hb : ¬ through t (axis r i) ≤ hull t (B r) := by
    intro h
    have hx := h (section_mem _ _)
    change proj r t (sectionMap r t (axis r i)) ∈ B r at hx
    rw [project] at hx
    exact axis_out _ i hx
  let S := {z : Vec (r+t) | z ∈ through t (axis r i) ∧ z ∉ hull t (B r) ∧ z ∉ U}
  have hd : 2^(t-1) ≤ S.ncard := by
    have h := outside_pair hb hi
    rwa [rank_through _ (axis_ne _),show 1+t-2 = t-1 by omega] at h
  have ht : Fintype.card (Fin (2^(t-1))) ≤ Fintype.card S := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ht
  let g : S ↪ Label r t := ⟨fun x => ⟨x.val,Or.inr (mem_iUnion.mpr ⟨i,x.property.1⟩),
    fun he => x.property.2.2 (he ▸ U.zero_mem)⟩,fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  exact ⟨f.trans g,fun j => (f j).property.2⟩


/-- A nonzero dual word is already nonzero on one lifted axis. At least
half of the points of that subspace occur in its support. -/
theorem dual_weight (hr : 0 < r) {w : Label r t → Bit} (hw : w ∈ FieldPlucker.rowSpace (column r t))
    (hn : w ≠ 0) : 2^t ≤ (Function.support w).ncard := by
  obtain ⟨L,hL⟩ := (FieldPlucker.mem_rowSpace_iff_linear _ _).mp hw
  have hker : L.ker ≠ ⊤ := by
    intro h
    apply hn
    funext x
    rw [← hL]
    exact LinearMap.mem_ker.mp (by rw [h]; exact mem_top)
  have miss : ∃ W : Space (r+t), ¬ W ≤ L.ker ∧ finrank Bit W = 1+t ∧
      ∀ z ∈ W, z ≠ 0 → z ∈ range (column r t) := by
    by_cases ha : ∀ i, through t (axis r i) ≤ L.ker
    · exact ⟨through t (last r),fun h => hker (generates_all hr ha h),
        rank_through _ (last_ne hr),supported (fun _ h => Or.inl (Or.inr h))⟩
    obtain ⟨i,hi⟩ := not_forall.mp ha
    exact ⟨through t (axis r i),hi,rank_through _ (axis_ne i),
      supported (fun _ h => Or.inr (mem_iUnion.mpr ⟨i,h⟩))⟩
  obtain ⟨W,hm,hd,hs⟩ := miss
  have hb := finrank_lt_finrank_of_lt (show W ⊓ L.ker < W from
    lt_of_le_of_ne inf_le_left (fun h => hm (inf_eq_left.mp h)))
  have hc : 2^finrank Bit ↥(W ⊓ L.ker) ≤ 2^t :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hu : (W : Set (Vec (r+t))) \ ↑(W ⊓ L.ker) ⊆ column r t '' Function.support w := by
    rintro z ⟨hz,hk⟩
    have hne : L z ≠ 0 := fun h => hk ⟨hz,h⟩
    obtain ⟨x,rfl⟩ := hs z hz (by intro h; exact hne (by rw [h,map_zero]))
    exact ⟨x,show w x ≠ 0 by rwa [← hL],rfl⟩
  refine le_trans ?_ ((ncard_le_ncard hu).trans (ncard_image_le (f := column r t)))
  rw [ncard_sdiff (show (↑(W ⊓ L.ker) : Set (Vec (r+t))) ⊆ W from inf_le_left),
    card_space,card_space,hd,pow_add,pow_one]
  omega

end Applications.Matroid.TrellisOrder.Cloud
