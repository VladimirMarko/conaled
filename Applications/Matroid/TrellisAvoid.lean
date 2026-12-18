import Applications.Matroid.TrellisCloudRatio

/-! # Greedy avoidance of short binary dependencies -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder.Cloud.Sparse
open FieldPlucker SyndromeDecoder Module Submodule Planes
open scoped Classical

variable {n d : ℕ}

def Clean (S : Finset (Vec n)) (d : ℕ) :=
  ∀ T ⊆ S, T.Nonempty → T.card ≤ d → ∑ x ∈ T, x ≠ 0

/-- Allow repetition and zero padding for a simple bound on the forbidden set. -/
def sums (S : Finset (Vec n)) : ℕ → Finset (Vec n)
  | 0 => {0}
  | j+1 => ((insert 0 S) ×ˢ sums S j).image (fun p => p.1 + p.2)

theorem sums_card (S : Finset (Vec n)) (d : ℕ) : (sums S d).card ≤ (S.card+1)^d := by
  induction d with
  | zero => simp [sums]
  | succ d ih =>
    rw [sums,pow_succ']
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul (Finset.card_insert_le _ _) ih

theorem sum_mem {S T : Finset (Vec n)} (ht : T ⊆ S) (hd : T.card ≤ d) :
    ∑ x ∈ T, x ∈ sums S d := by
  induction d generalizing T with
  | zero =>
    have : T = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [this,sums]
  | succ d ih =>
    rw [sums,Finset.mem_image]
    rcases T.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨(0,0),Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _,
        by simpa using ih (Finset.empty_subset S) (by simp)⟩,by simp⟩
    refine ⟨(x,∑ y ∈ T.erase x, y),Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem (ht hx),
      ih ((Finset.erase_subset _ _).trans ht) (by rw [Finset.card_erase_of_mem hx]; omega)⟩,?_⟩
    exact Finset.add_sum_erase T (fun x => x) hx

theorem fresh {S : Finset (Vec n)} {x : Vec n} (hd : 1 ≤ d) (hx : x ∉ sums S d) :
    x ∉ S := by
  intro h
  apply hx
  simpa using sum_mem (Finset.singleton_subset_iff.mpr h) (by simpa using hd)

theorem Clean.insert {S : Finset (Vec n)} (h : Clean S d) {x : Vec n}
    (hx : x ∉ sums S d) : Clean (insert x S) d := by
  intro T ht hn hc hz
  by_cases he : x ∈ T
  · have hs : T.erase x ⊆ S := by
      intro y hy
      exact (Finset.mem_insert.mp (ht (Finset.mem_erase.mp hy).2)).resolve_left
        (Finset.mem_erase.mp hy).1
    have eq : x = ∑ y ∈ T.erase x, y := by
      have h0 := (Finset.add_sum_erase T (fun x => x) he).trans hz
      exact funext fun i => CharTwo.add_eq_zero.mp (congrFun h0 i)
    exact hx (eq.symm ▸ sum_mem hs ((Finset.card_le_card (Finset.erase_subset _ _)).trans hc))
  exact h T (fun y hy => (Finset.mem_insert.mp (ht hy)).resolve_left (by rintro rfl; contradiction))
    hn hc hz

abbrev col (S : Finset (Vec n)) : S → Vec n := Subtype.val

theorem Clean.weight {S : Finset (Vec n)} (h : Clean S d) {w : S → Bit}
    (hw : w ∈ dependencySpace (col S)) (hn : w ≠ 0) : d < (Function.support w).ncard := by
  let T := (Function.support w).toFinset
  have he : (T : Set S) = Function.support w := Set.coe_toFinset _
  rw [← he,Set.ncard_coe_finset]
  by_contra! hc
  have ht : T.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i,show i ∈ (T : Set S) by rw [he]; exact hi⟩
  apply h (T.image (col S)) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact i.property) (ht.image _) (Finset.card_image_le.trans hc)
  rw [Finset.sum_image (show Set.InjOn (col S) T from Subtype.val_injective.injOn)]
  have hz := (mem_dependencySpace_iff_sum _ _).mp hw
  rw [← Finset.sum_subset (Finset.subset_univ T) (by
    intro i _ hi
    have hi' : w i = 0 := by simpa [T,Function.mem_support] using hi
    rw [hi',zero_smul])] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i hi
  have hi' : w i ≠ 0 := by simpa [T,Function.mem_support] using hi
  have ho : w i = 1 := (show ∀ a : Bit, a ≠ 0 → a = 1 by decide) _ hi'
  rw [ho,one_smul]

end Applications.Matroid.TrellisOrder.Cloud.Sparse
