import Applications.Matroid.BlockChoice

/-! # State dimensions from one representative of each repeated column -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open FieldPlucker ColumnReduction Set
variable {E B k : Type*} [Field k] [DecidableEq k] {r : ℕ}
  {parts : B → List E} {tag : E → B} (hf : Fibres parts tag)

section
include hf
theorem Fibres.onto : Function.Surjective tag := by
  intro b
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (hf.nonempty b)
  exact ⟨x,(hf.mem b x).mp hx⟩

theorem Fibres.mem_blocks (bs : List B) (x : E) :
    x ∈ bs.flatMap parts ↔ tag x ∈ bs := by
  simp [List.mem_flatMap,hf.mem]

theorem Fibres.distinct {bs : List B} (hn : bs.Nodup) : (bs.flatMap parts).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun b _ => hf.nodup b,hn.imp ?_⟩
  intro b c h x hb hc
  exact h (((hf.mem b x).mp hb).symm.trans ((hf.mem c x).mp hc))

theorem Fibres.image_blocks (bs : List B) :
    tag '' labels (bs.flatMap parts) = labels bs := by
  ext b
  obtain ⟨x,rfl⟩ := hf.onto b
  exact ⟨by rintro ⟨y,hy,h⟩; exact h ▸ (hf.mem_blocks bs y).mp hy,
    fun h => ⟨x,(hf.mem_blocks bs x).mpr h,rfl⟩⟩

theorem Fibres.image_compl (bs : List B) :
    tag '' (labels (bs.flatMap parts))ᶜ = (labels bs)ᶜ := by
  ext b
  obtain ⟨x,rfl⟩ := hf.onto b
  exact ⟨by rintro ⟨y,hy,h⟩; exact h ▸ mt (hf.mem_blocks bs y).mpr hy,
    fun h => ⟨x,mt (hf.mem_blocks bs x).mp h,rfl⟩⟩

/-- The split class is visible on both sides of the cut. -/
theorem Fibres.images_inside {b : B} {bs : List B} (hb : b ∉ bs) {x y : E} {ys : List E}
    (hp : parts b = x :: y :: ys) :
    let S := labels (y :: (ys ++ bs.flatMap parts))
    tag '' S = labels (b :: bs) ∧ tag '' Sᶜ = (labels bs)ᶜ := by
  intro S
  have hx := (hf.mem b x).mp (by simp [hp])
  have hy := (hf.mem b y).mp (by simp [hp])
  have hs : x ∉ S := by
    have hd := hf.nodup b
    rw [hp] at hd
    obtain ⟨hne,hnot⟩ := not_or.mp (mt List.mem_cons.mpr (List.nodup_cons.mp hd).1)
    simp [S,hne,hnot,hf.mem_blocks,hx,hb]
  have hsub : labels (bs.flatMap parts) ⊆ S := by
    intro e he
    simp [S,mem_labels.mp he]
  constructor
  · rw [← hf.image_blocks (b :: bs),List.flatMap_cons,hp,List.cons_append,List.cons_append]
    rw [labels_cons,image_insert_eq,hx,insert_eq_of_mem (show b ∈ tag '' S from
      ⟨y,by simp [S],hy⟩)]
  apply Subset.antisymm
  · rw [← hf.image_compl bs]
    exact image_mono (compl_subset_compl.mpr hsub)
  intro c hc
  by_cases he : c = b
  · exact ⟨x,hs,hx.trans he.symm⟩
  obtain ⟨e,rfl⟩ := hf.onto c
  refine ⟨e,?_,rfl⟩
  intro h
  apply hc
  have hm := (hf.mem_blocks (b :: bs) e).mp (by
    rw [List.flatMap_cons,hp,List.cons_append,List.cons_append]
    exact List.mem_cons_of_mem _ h)
  exact (List.mem_cons.mp hm).resolve_left he

end

variable [Fintype E] (v : B → Fin r → k) (all : List B)

/-- Each rank scan may use one copy of a class on each side where it occurs. -/
theorem repeated_dimension (onto : Function.Surjective tag) (ha : ∀ b, b ∈ all) (xs : List E) (us vs : List B)
    (hu : tag '' labels xs = labels us) (hv : tag '' (labels xs)ᶜ = labels vs) :
    dimension (dependencySpace (v ∘ tag)) xs =
      (orderedBasis v us).length + (orderedBasis v vs).length - (orderedBasis v all).length := by
  have hi : (v ∘ tag) '' labels xs = v '' labels us := by rw [image_comp,hu]
  have hj : (v ∘ tag) '' (labels xs)ᶜ = v '' labels vs := by rw [image_comp,hv]
  have hm : range (v ∘ tag) = v '' labels all := by
    rw [range_comp,onto.range_eq,show labels all = univ by ext; simp [ha]]
  unfold dimension
  rw [← rowSpace_orthogonal,finrank_codeState_dual,orderedBasis_length,orderedBasis_length,
    orderedBasis_length,← hi,← hj,← hm,← finrank_puncture_rowSpace,← finrank_puncture_rowSpace,
    ← finrank_rowSpace_eq,← finrank_codeState_add,Nat.add_sub_cancel]

end Applications.Matroid.TrellisOrder
