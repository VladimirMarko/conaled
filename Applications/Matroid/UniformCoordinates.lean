import Applications.Matroid.CorankRelations

/-! # Exchange and term counts on uniform coordinate supports -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] {r n : ℕ}

/-- Every tuple without a repeated label is supported. -/
def FullSupport (p : PluckerCoordinates F E r) : Prop :=
  ∀ x, Function.Injective x → p x ≠ 0

theorem FullSupport.exchange {p : PluckerCoordinates F E r} (hp : p.FullSupport) :
    _root_.Matroid.ExchangeProperty p.IsBase := by
  intro B D hb hd x hx
  have hn : ¬ D ⊆ B := by
    intro hs
    have he := eq_of_subset_of_ncard_le hs (hb.ncard.trans_le hd.ncard.ge) hb.finite
    exact hx.2 (he.symm ▸ hx.1)
  obtain ⟨y,hy⟩ := not_subset.mp hn
  refine ⟨y,hy,?_⟩
  obtain ⟨v,rfl,hv⟩ := hb
  obtain ⟨i,rfl⟩ := hx.1
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hi := p.injective_of_ne_zero hv
    refine ⟨Fin.cons y (v ∘ i.succAbove),?_,hp _ ?_⟩
    · rw [Fin.range_cons,range_delete hi]
    · apply Fin.cons_injective_of_injective
      · rw [range_delete hi]
        exact fun hz ↦ hy.2 hz.1
      exact hi.comp Fin.succAbove_right_injective

/-- For injective tuples, a nonzero term corresponds to precisely one
label of the long tuple outside the short one. -/
theorem FullSupport.term_count {p : PluckerCoordinates F E (n+1)} (hp : p.FullSupport)
    {x : Fin (n+2) → E} {y : Fin n → E} (hx : Function.Injective x)
    (hy : Function.Injective y) :
    nonzeroCount (Finset.univ.val.map (p.relationTerms x y)) = (range x \ range y).ncard := by
  classical
  let s := Finset.univ.filter (fun i ↦ p.relationTerms x y i ≠ 0)
  have ht (i : Fin (n+2)) : i ∈ s ↔ x i ∉ range y := by
    simp only [s,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun h hi ↦ h (p.relationTerms_zero_of_mem x y i hi),fun hi ↦ ?_⟩
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ Tract.epsilon_ne_zero)
      (hp _ (hx.comp Fin.succAbove_right_injective)))
      (hp _ (Fin.cons_injective_of_injective hi hy))
  have he : x '' (s : Set (Fin (n+2))) = range x \ range y := by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨mem_range_self _,(ht i).mp hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,(ht i).mpr hi,rfl⟩
  rw [← he,ncard_image_of_injective _ hx,ncard_coe_finset]
  unfold nonzeroCount
  rw [Multiset.countP_map]
  rfl

open Classical in
/-- Constant value one on the uniform support when swapping preserves
the coefficient. A single embedding supplies nonvanishing. -/
noncomputable def uniformOn (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F]
    (he : Tract.epsilon (F := F) = 1) (b : Fin r ↪ E) : PluckerCoordinates F E r where
  toFun x := if Function.Injective x then 1 else 0
  nonzero := ⟨b,by simp [b.injective]⟩
  repeated _ _ _ h e := ite_eq_right fun hi ↦ h (hi e)
  swap x i j _ := by simp [he,(Equiv.swap i j).injective_comp]

theorem uniformOn_full (he : Tract.epsilon (F := F) = 1) (b : Fin r ↪ E) :
    (uniformOn F he b).FullSupport :=
  fun x hx ↦ by simp [uniformOn,hx]

end Applications.Matroid.PluckerCoordinates
