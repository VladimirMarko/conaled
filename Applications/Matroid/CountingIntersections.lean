import Applications.Matroid.CountingTract
import Applications.Matroid.IntersectionRelations
import Applications.Matroid.LowRankRelations

/-! # Testing bounded and strong coordinates by circuit and cocircuit intersection sizes -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set Coefficients
variable {E : Type*} {r : ℕ}

/-- When nullity depends only on the number of nonzero terms, bounded
relations can be checked on circuit and cocircuit intersections. -/
theorem PluckerCoordinates.bounded_iff_intersections_of_count
    {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
    {p : PluckerCoordinates F E r} {M : _root_.Matroid E}
    (hs : ∀ B, M.IsBase B ↔ p.IsBase B) (P : ℕ → Prop)
    (hP : ∀ s : Multiset F, IsNull s ↔ P (nonzeroCount s)) (m : ℕ) :
    p.Bounded m ↔ ∀ C K, M.IsCircuit C → M.IsCocircuit K → (C ∩ K).ncard ≤ m → P (C ∩ K).ncard := by
  have hzero : P 0 := (hP 0).mp null_empty
  constructor
  · intro hp C K hc hk hm
    by_cases hn : (C ∩ K).Nonempty
    case neg => rwa [not_nonempty_iff_eq_empty.mp hn,ncard_empty]
    cases r with
    | zero =>
      obtain ⟨e,_,he⟩ := hn
      obtain ⟨D,hd,hed,_⟩ := exists_fundCocircuit hk he
      obtain ⟨x,rfl,_⟩ := (hs _).mp hd
      obtain ⟨i,_⟩ := hed
      exact Fin.elim0 i
    | succ n =>
      obtain ⟨x,y,hx,_,hd,he⟩ := realize_intersection_exact hs hc hk hn
      have h := (hP _).mp (hp x y (by rwa [hd]))
      rwa [p.term_count_eq x y hx,he] at h
  · intro h
    cases r with
    | zero => trivial
    | succ n =>
      apply (p.bounded_iff_injective _).mpr
      intro x y hx _ _ hm
      rw [NullFamily,hP,p.term_count_eq x y hx]
      by_cases hn : (p.termSupport x y).Nonempty
      · obtain ⟨C,K,hc,hk,he⟩ := termSupport_intersection hs hx hn
        rw [he]
        apply h C K hc hk
        rw [← he]
        exact (ncard_le_ncard (p.termSupport_subset_sdiff x y) (finite_range x).sdiff).trans hm
      rwa [not_nonempty_iff_eq_empty.mp hn,ncard_empty]

/-- When nullity depends only on the number of nonzero terms, all strong
relations can be checked on circuit and cocircuit intersections. -/
theorem PluckerCoordinates.strong_iff_intersections_of_count
    {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
    {p : PluckerCoordinates F E r} {M : _root_.Matroid E}
    (hs : ∀ B, M.IsBase B ↔ p.IsBase B) (P : ℕ → Prop)
    (hP : ∀ s : Multiset F, IsNull s ↔ P (nonzeroCount s)) :
    p.Strong ↔ ∀ C K, M.IsCircuit C → M.IsCocircuit K → P (C ∩ K).ncard := by
  constructor
  · intro hp C K hc hk
    exact (bounded_iff_intersections_of_count hs P hP _).mp
      (hp.bounded _) C K hc hk le_rfl
  · intro h
    exact p.bounded_rank_succ_iff.mp
      ((bounded_iff_intersections_of_count hs P hP _).mpr fun C K hc hk _ ↦ h C K hc hk)

namespace Coefficients.CountingTract
variable {m : ℕ} [Fact (2 ≤ m)]

theorem strong_iff_intersections [Finite E] {p : PluckerCoordinates (Carrier m) E r}
    (hp : p.Weak) :
    p.Strong ↔ ∀ C K, (p.native hp).IsCircuit C → (p.native hp).IsCocircuit K →
      (C ∩ K).ncard ≤ m := by
  rw [PluckerCoordinates.strong_iff_intersections_of_count (p.native_isBase hp)
    (fun k ↦ k ≠ 1 ∧ k ≤ m) null_iff]
  refine ⟨fun h C K hc hk ↦ (h C K hc hk).2,fun h C K hc hk ↦ ⟨?_,h C K hc hk⟩⟩
  intro he
  obtain ⟨e,he⟩ := ncard_eq_one.mp he
  have hn := hc.isCocircuit_inter_nontrivial hk
    (show (C ∩ K).Nonempty by rw [he]; exact singleton_nonempty e)
  rw [he] at hn
  exact hn.not_subsingleton (subsingleton_singleton)

end Coefficients.CountingTract
end Applications.Matroid
