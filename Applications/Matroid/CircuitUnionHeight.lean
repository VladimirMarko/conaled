import Applications.Matroid.CircuitElimination

/-! # Height of a union of circuits -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.CircuitUnion
open Set
variable {E : Type*} {P : Set E → Prop} {U V I : Set E} {n : ℕ}
  {M : _root_.Matroid E}

/-- Members of the union lattice, including the empty union. -/
def Covered (P : Set E → Prop) (U : Set E) : Prop :=
  ∀ x ∈ U, ∃ C, P C ∧ x ∈ C ∧ C ⊆ U

theorem covered (h : P U) : Covered P U := fun _ hx => ⟨U,h,hx,Subset.rfl⟩

theorem Covered.union (h : Covered P U) (g : Covered P V) : Covered P (U ∪ V) := by
  rintro x (hx|hx)
  · obtain ⟨C,hc,hx',hs⟩ := h x hx
    exact ⟨C,hc,hx',hs.trans subset_union_left⟩
  obtain ⟨C,hc,hx',hs⟩ := g x hx
  exact ⟨C,hc,hx',hs.trans subset_union_right⟩

/-- Count strict inclusions from the bottom, with no choice of maximal chain. -/
inductive Chain (P : Set E → Prop) : Set E → ℕ → Prop
  | empty : Chain P ∅ 0
  | step {U V : Set E} {n : ℕ} : Chain P U n → U ⊂ V → Covered P V → Chain P V (n+1)

theorem Chain.covered (h : Chain P U n) : Covered P U := by
  cases h with
  | empty => exact fun _ h => h.elim
  | step _ _ h => exact h

def Height (P : Set E → Prop) (U : Set E) (n : ℕ) : Prop :=
  Chain P U n ∧ ∀ ⦃m⦄, Chain P U m → m ≤ n

variable [Finite E]

/-- Extending inside a larger union can leave one newly added label out
of a basis, since that label belongs to a circuit of the larger union. -/
private theorem strict (hs : V ⊂ U) (hu : Covered M.IsCircuit U)
    (hi : M.IsBasis I U) :
    ∃ J, M.IsBasis J V ∧ (V \ J).ncard < (U \ I).ncard := by
  obtain ⟨e,he,hev⟩ := Set.exists_of_ssubset hs
  obtain ⟨C,hc,hec,hcu⟩ := hu e he
  have hve : V ⊆ U \ {e} := by have := hs.1; grind
  obtain ⟨J,hj⟩ := M.exists_isBasis V (hs.1.trans hi.subset_ground)
  obtain ⟨K,hk,hjk⟩ := hj.indep.subset_isBasis_of_subset (hj.subset.trans hve)
    (sdiff_subset.trans hi.subset_ground)
  have hku : M.IsBasis K U := by
    apply hk.isBasis_of_closure_eq_closure (hk.subset.trans sdiff_subset) _ hi.subset_ground
    apply Subset.antisymm (M.closure_subset_closure sdiff_subset)
    have he' := M.closure_subset_closure (sdiff_subset_sdiff_left (t := {e}) hcu)
      (hc.mem_closure_sdiff_singleton_of_mem hec)
    have hu' : U ⊆ M.closure (U \ {e}) := by
      intro x hx
      by_cases heq : x = e
      · exact heq.symm ▸ he'
      exact M.subset_closure (U \ {e}) (sdiff_subset.trans hi.subset_ground) ⟨hx,heq⟩
    exact (M.closure_subset_closure hu').trans (M.closure_closure _).subset
  have hjk' : J = K ∩ V := hj.eq_of_subset_indep (hk.indep.subset inter_subset_left)
    (subset_inter hjk hj.subset) inter_subset_right
  have heq : K.ncard = I.ncard := by rw [ncard_def,ncard_def,hku.encard_eq_encard hi]
  refine ⟨J,hj,?_⟩
  rw [ncard_sdiff hi.subset,← heq,← ncard_sdiff hku.subset]
  refine ncard_lt_ncard ?_ (toFinite _)
  have hke := hk.subset
  have := hs.1
  exact ⟨by grind,fun h => hev (h (show e ∈ U \ K by grind)).1⟩

theorem Chain.bound (h : Chain M.IsCircuit U n) (hi : M.IsBasis I U) :
    n ≤ (U \ I).ncard := by
  induction h generalizing I with
  | empty => exact Nat.zero_le _
  | step _ hs hu ih =>
    obtain ⟨J,hj,hlt⟩ := strict hs hu hi
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hj) hlt)

private theorem build (hi : M.IsBasis I U) (A : Set E) (ha : A ⊆ U \ I) :
    ∃ V, V ⊆ I ∪ A ∧ Chain M.IsCircuit V A.ncard := by
  induction A, toFinite A using Set.Finite.induction_on with
  | empty => exact ⟨∅,empty_subset _,by rw [ncard_empty]; exact .empty⟩
  | @insert y A hy hf ih =>
    have ha' := (insert_subset_iff.mp ha)
    obtain ⟨V,hv,ch⟩ := ih ha'.2
    have hc := hi.indep.fundCircuit_isCircuit (hi.subset_closure ha'.1.1) ha'.1.2
    have hy' := M.mem_fundCircuit y I
    have hs := M.fundCircuit_subset_insert y I
    have hn : y ∉ V := fun h => hy ((hv h).resolve_left ha'.1.2)
    have cov := ch.covered
    rw [ncard_insert_of_notMem hy hf]
    exact ⟨V ∪ M.fundCircuit y I,by grind,
      .step ch ⟨subset_union_left,fun h => hn (h (Or.inr hy'))⟩ (cov.union (covered hc))⟩

theorem height (hu : Covered M.IsCircuit U) (hi : M.IsBasis I U) :
    Height M.IsCircuit U (U \ I).ncard := by
  obtain ⟨V,hv,ch⟩ := build hi (U \ I) Subset.rfl
  have hs : V ⊆ U := hv.trans (union_subset hi.subset sdiff_subset)
  refine ⟨?_,fun _ h => h.bound hi⟩
  by_cases h : V = U
  · subst V; exact ch
  exact False.elim (Nat.not_succ_le_self _ ((ch.step (ssubset_of_subset_of_ne hs h) hu).bound hi))

theorem height_iff (hu : Covered M.IsCircuit U) (hi : M.IsBasis I U) :
    Height M.IsCircuit U n ↔ n = U.ncard - (M.eRk U).toNat := by
  have ht := height hu hi
  rw [← hi.encard_eq_eRk,← ncard_def,← ncard_sdiff hi.subset]
  exact ⟨fun h => le_antisymm (ht.2 h.1) (h.2 ht.1),fun h => h.symm ▸ ht⟩

end Applications.Matroid.CircuitUnion
