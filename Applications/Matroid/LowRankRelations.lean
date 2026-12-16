import Applications.Matroid.BoundedRelations
import Applications.Matroid.DegenerateRelations

/-! # Automatic low-index relations over tracts -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] {n r : ℕ}

private theorem exceptional_positions {x : Fin (n+2) → E} {y : Fin n → E}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hd : (range x \ range y).ncard ≤ 2) :
    ∃ a b : Fin (n+1), a ≤ b ∧ range x \ range y = {x a.castSucc,x b.succ} := by
  have hs := ncard_le_ncard (inter_subset_right (s := range x)) (finite_range y)
  have hc := ncard_inter_add_ncard_sdiff_eq_ncard (range x) (range y) (finite_range x)
  rw [ncard_range_of_injective hy,Nat.card_fin] at hs
  rw [ncard_range_of_injective hx,Nat.card_fin] at hc
  obtain ⟨u,v,hne,he⟩ := ncard_eq_two.mp (show (range x \ range y).ncard = 2 by omega)
  have hu : u ∈ range x \ range y := by rw [he]; simp
  have hv : v ∈ range x \ range y := by rw [he]; simp
  obtain ⟨i,rfl⟩ := hu.1
  obtain ⟨j,rfl⟩ := hv.1
  exact ordered_positions (R := fun i j ↦ range x \ range y = {x i,x j})
    (fun _ _ h ↦ h.trans (pair_comm _ _)) (fun h ↦ hne (congrArg x h)) he

private theorem tail_permutation {x : Fin (n+2) → E} {y : Fin n → E}
    (hx : Function.Injective x) (hy : Function.Injective y)
    {a b : Fin (n+1)} (hab : a ≤ b) (he : range x \ range y = {x a.castSucc,x b.succ}) :
    let z := (x ∘ a.castSucc.succAbove) ∘ b.succAbove
    ∃ σ : Equiv.Perm (Fin n), z ∘ σ = y := by
  let z := (x ∘ a.castSucc.succAbove) ∘ b.succAbove
  have hz : Function.Injective z :=
    (hx.comp Fin.succAbove_right_injective).comp Fin.succAbove_right_injective
  have hs : range z ⊆ range y := by
    rintro _ ⟨k,rfl⟩
    by_contra hn
    have hm : z k ∈ range x \ range y := ⟨⟨_,rfl⟩,hn⟩
    rw [he] at hm
    rcases hm with h | h
    · exact Fin.succAbove_ne _ _ (hx h)
    · have hh : a.castSucc.succAbove (b.succAbove k) = b.succ := hx h
      rw [← Fin.succAbove_castSucc_of_le _ _ hab] at hh
      exact Fin.succAbove_ne b k (Fin.succAbove_right_injective hh)
  have hr := eq_of_subset_of_ncard_le hs
    (by rw [ncard_range_of_injective hz,ncard_range_of_injective hy]) (finite_range y)
  let σ := ((Equiv.ofInjective y hy).trans (Set.equivOfEq hr.symm)).trans
    (Equiv.ofInjective z hz).symm
  exact ⟨σ,funext fun i ↦ Equiv.apply_ofInjective_symm hz _⟩

/-- With injective tuples and at most two exceptional labels, the short
tuple is a permutation of the common tail after deleting both positions. -/
theorem null_of_two (p : PluckerCoordinates F E (n+1)) (x : Fin (n+2) → E) (y : Fin n → E)
    (hd : (range x \ range y).ncard ≤ 2) : NullFamily (p.relationTerms x y) := by
  by_cases hx : Function.Injective x
  case neg => exact p.null_of_repeated_long hx y
  by_cases hy : Function.Injective y
  case neg => exact p.null_of_repeated_tail x hy
  obtain ⟨a,b,hab,he⟩ := exceptional_positions hx hy hd
  refine Tract.nullFamily_pair _ (ne_of_lt (Fin.castSucc_lt_succ_iff.mpr hab))
    (p.relationTerms_pair x y hab ?_) ?_
  · obtain ⟨σ,hσ⟩ := tail_permutation hx hy hab he
    rw [← hσ]
    exact p.cons_cross _ _ _ σ
  intro k hka hkb
  apply p.relationTerms_zero_of_mem
  by_contra hn
  have hm : x k ∈ range x \ range y := ⟨mem_range_self _,hn⟩
  rw [he] at hm
  exact hm.elim (fun e ↦ hka (hx e)) (fun e ↦ hkb (hx e))

/-- It suffices to test injective tuples with at least three exceptional
labels, even when the upper bound is smaller than three. -/
theorem bounded_iff_injective (p : PluckerCoordinates F E (n+1)) (m : ℕ) :
    p.Bounded m ↔ ∀ x y, Function.Injective x → Function.Injective y →
      3 ≤ (range x \ range y).ncard → (range x \ range y).ncard ≤ m →
      NullFamily (p.relationTerms x y) := by
  refine ⟨fun hp x y _ _ _ hd ↦ hp x y hd,?_⟩
  intro h x y hd
  by_cases hx : Function.Injective x
  case neg => exact p.null_of_repeated_long hx y
  by_cases hy : Function.Injective y
  case neg => exact p.null_of_repeated_tail x hy
  by_cases hl : 3 ≤ (range x \ range y).ncard
  · exact h x y hx hy hl hd
  exact p.null_of_two x y (by omega)

variable (p : PluckerCoordinates F E r)

theorem bounded_two : p.Bounded 2 := by
  cases r with
  | zero => trivial
  | succ => exact p.null_of_two

theorem bounded_three_iff : p.Bounded 3 ↔ p.ThreeTerm := by
  refine ⟨fun h ↦ h.threeTerm le_rfl,?_⟩
  intro h
  cases r with
  | zero => trivial
  | succ =>
    exact (p.bounded_iff_injective 3).mpr fun x y _ _ hlo hhi ↦
      h x y (le_antisymm hhi hlo)

theorem strong_of_rank_le_one (hr : r ≤ 1) : p.Strong :=
  p.bounded_rank_succ_iff.mp (p.bounded_two.mono (by omega))

theorem strong_iff_threeTerm_of_rank_le_two (hr : r ≤ 2) : p.Strong ↔ p.ThreeTerm :=
  ⟨p.strong_threeTerm,fun h ↦
    p.bounded_rank_succ_iff.mp ((p.bounded_three_iff.mpr h).mono (by omega))⟩

end Applications.Matroid.PluckerCoordinates
