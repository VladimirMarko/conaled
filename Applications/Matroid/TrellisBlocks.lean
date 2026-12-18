import Applications.Matroid.CutBlocks
import Applications.Matroid.TrellisCost

/-! # Disjoint parallel and series blocks of a linear code -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.TrellisOrder
open CutBlocks ColumnReduction FieldPlucker Module Set
open scoped _root_.Matroid
variable {E B k : Type*} [Field k] [Fintype E] (C : Submodule k (E → k)) (tag : E → B)

/-- Mutual singleton closure also allows a block of loops. -/
def Parallel (M : _root_.Matroid E) (tag : E → B) (b : B) : Prop :=
  ∀ x y, tag x = b → tag y = b → y ∈ M.closure {x}

/-- Choose the primal or dual separately on each fibre of the partition. -/
def Mixed : Prop :=
  ∀ b, Parallel (coordinateMatroid C) tag b ∨ Parallel (coordinateMatroid C)✶ tag b

theorem closure_of_equal (x y : E) (h : ∀ w ∈ C, w y = w x) :
    y ∈ (coordinateMatroid C).closure {x} := by
  let b := finBasis k C
  let v := fun e i => (b i).val e
  have hv := subspace_basis_minor C b
  have hm : coordinateMatroid C = columnMatroid v hv := by
    unfold coordinateMatroid
    rw [ofSubspace_eq_basis (⟨C,rfl⟩ : RankSubspace k E (finrank k C)) b]
    rfl
  rw [hm,column_closure,show v y = v x from funext fun i => h _ (b i).property]
  exact Submodule.subset_span (mem_image_of_mem v (mem_singleton x))

def stateDim (S : Set E) : ℕ := finrank k (CodeState C S)

private theorem rank_le {b : B} (h : Parallel (coordinateMatroid C) tag b) (S T : Set E)
    (hx : ∃ x ∈ S, tag x = b) (he : ∀ e, tag e ≠ b → (e ∈ T ↔ e ∈ S)) :
    ((coordinateMatroid C).eRk T).toNat ≤ ((coordinateMatroid C).eRk S).toNat := by
  obtain ⟨x,hx,hb⟩ := hx
  have ht : T ⊆ (coordinateMatroid C).closure S := by
    intro y hy
    by_cases hi : tag y = b
    · exact (coordinateMatroid C).closure_subset_closure (singleton_subset_iff.mpr hx)
        (h x y hb hi)
    exact (coordinateMatroid C).mem_closure_of_mem ((he y hi).mp hy) (by simp [coordinateMatroid])
  have hr := (coordinateMatroid C).eRk_mono ht
  rw [_root_.Matroid.eRk_closure_eq] at hr
  exact ENat.toNat_le_toNat hr (by simp [coordinateMatroid_eRk])

private theorem parallel_le {b : B} (h : Parallel (coordinateMatroid C) tag b) (S T : Set E)
    (hx : ∃ x ∈ S, tag x = b) (hy : ∃ y ∉ S, tag y = b)
    (he : ∀ e, tag e ≠ b → (e ∈ T ↔ e ∈ S)) : stateDim C T ≤ stateDim C S := by
  unfold stateDim
  rw [finrank_codeState,finrank_codeState]
  exact Nat.sub_le_sub_right (Nat.add_le_add (rank_le C tag h S T hx he)
    (rank_le C tag h Sᶜ Tᶜ hy (fun e hn => not_congr (he e hn)))) _

theorem split (h : Mixed C tag) : Split tag (stateDim C) := by
  intro b S T hx hy he
  rcases h b with hp|hp
  · exact parallel_le C tag hp S T hx hy he
  rw [← coordinateMatroid_codeDual] at hp
  simpa only [stateDim,finrank_codeState_dual] using
    parallel_le (codeDual C) tag hp S T hx hy he

omit [Fintype E] in
private theorem threshold (w : ℕ) (xs : List E) :
    CutBlocks.segment ((fun n => if w < n then 1 else 0) ∘ stateDim C) false xs [] = 0 ↔
      price C .peak xs ≤ w := by
  induction xs with
  | nil => exact iff_of_true rfl (Nat.zero_le _)
  | cons x xs ih =>
    rw [CutBlocks.segment,price_cons,charge,max_le_iff,Nat.add_eq_zero_iff,ih]
    simp only [Bool.false_eq_true,↓reduceIte,List.append_nil,Function.comp_apply]
    change ((if w < stateDim C (labels (x :: xs)) then 1 else 0) = 0 ∧ _) ↔
      stateDim C (labels (x :: xs)) ≤ w ∧ _
    split <;> omega

omit [Fintype E] in
private theorem additive (w p : ℕ) (xs : List E) :
    CutBlocks.segment ((fun n => 2 * 2^n + if n ≤ w then 0 else p) ∘ stateDim C) false xs [] =
      price C (.penalized w p) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [CutBlocks.segment,price_cons,charge,ih]
    simp only [Bool.false_eq_true,↓reduceIte,List.append_nil,Function.comp_apply,dimension,stateDim]
    exact Nat.add_right_comm _ _ _

omit [Fintype E] in
theorem price_le {xs ys : List E} (h : Improves (stateDim C) xs ys) (o : Objective) :
    price C o xs ≤ price C o ys := by
  have add (w p : ℕ) : price C (.penalized w p) xs ≤ price C (.penalized w p) ys := by
    rw [← additive,← additive]
    apply h.le
    intro i j hij
    have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hij
    dsimp
    split_ifs <;> omega
  cases o with
  | peak =>
    rw [← threshold]
    apply Nat.eq_zero_of_le_zero
    refine le_trans (h.le _ ?_) (le_of_eq ((threshold C _ ys).mpr le_rfl))
    intro i j hij
    dsimp
    split_ifs <;> omega
  | tests =>
    have zero (zs : List E) : price C (.penalized 0 0) zs = price C .tests zs := by
      induction zs with
      | nil => rfl
      | cons x zs ih => rw [price_cons,price_cons,charge,charge,ih]; simp
    rw [← zero,← zero]
    exact add 0 0
  | penalized w p => exact add w p

theorem group_le (h : Mixed C tag) (parts : B → List E)
    (hd : ∀ b, (parts b).Nodup) (hf : ∀ b e, e ∈ parts b ↔ tag e = b)
    (xs : List E) (hn : xs.Nodup) (ha : ∀ e, e ∈ xs) :
    ∃ bs : List B, bs.Nodup ∧ (∀ b, b ∈ bs ↔ ∃ e, tag e = b) ∧
      (bs.flatMap parts).Perm xs ∧ ∀ o, price C o (bs.flatMap parts) ≤ price C o xs := by
  obtain ⟨bs,hb,hm,hi⟩ := group (split C tag h) parts hd hf xs hn ha
  exact ⟨bs,hb,hm,hi.perm,price_le C hi⟩

end Applications.Matroid.TrellisOrder
