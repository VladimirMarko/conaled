import Applications.Matroid.DeletionSigns

/-! # Cancellation for repeated labels and two exceptional positions -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]

/-- With just two possible nonzero terms, nullity forces them to be opposite. -/
theorem Coefficients.Tract.nullFamily_pair_iff {ι : Type*} [Fintype ι] (f : ι → F)
    {i j : ι} (hij : i ≠ j)
    (hz : ∀ k, k ≠ i → k ≠ j → f k = 0) : NullFamily f ↔ f j = Tract.epsilon * f i := by
  classical
  let s := (Finset.univ.erase i).erase j
  have hu : (Finset.univ : Finset ι).val = i ::ₘ j ::ₘ s.val := by
    have hj : j ∈ (Finset.univ.erase i).val := by change j ∈ Finset.univ.erase i; simp [hij.symm]
    unfold s
    rw [Finset.erase_val,Multiset.cons_erase hj,Finset.erase_val,
      Multiset.cons_erase (show i ∈ (Finset.univ : Finset ι).val by simp)]
  have hs : s.val.map f = s.val.map (fun _ ↦ (0 : F)) := by
    apply Multiset.map_congr rfl
    intro k hk
    change k ∈ s at hk
    simp [s] at hk
    exact hz k hk.2 hk.1
  rw [NullFamily,hu,Multiset.map_cons,Multiset.map_cons,hs,Multiset.map_const']
  generalize s.val.card = n
  induction n with
  | zero =>
    rw [Multiset.replicate_zero]
    refine ⟨fun h ↦ ?_,fun he ↦ he.symm ▸ Tract.null_pair _⟩
    by_cases hi : f i = 0
    · rw [hi,null_zero_cons,Tract.null_singleton_iff] at h
      rw [hi,mul_zero,h]
    have ht := Tract.scale (Units.mk0 (f i) hi)⁻¹ h
    have he : (f i)⁻¹ * f j = Tract.epsilon := Tract.eq_epsilon (by simpa [hi] using ht)
    rw [← he,mul_comm,← mul_assoc,mul_inv_cancel₀ hi,one_mul]
  | succ n ih =>
    rw [Multiset.replicate_succ,Multiset.cons_swap _ 0,Multiset.cons_swap _ 0,null_zero_cons]
    exact ih

/-- Zero padding of a single opposite pair needs no closure under addition. -/
theorem Coefficients.Tract.nullFamily_pair {ι : Type*} [Fintype ι] (f : ι → F)
    {i j : ι} (hij : i ≠ j) (he : f j = Tract.epsilon * f i)
    (hz : ∀ k, k ≠ i → k ≠ j → f k = 0) : NullFamily f := by
  exact (Tract.nullFamily_pair_iff f hij hz).mpr he

namespace PluckerCoordinates
variable {n : ℕ} (p : PluckerCoordinates F E (n+1))
  {x : Fin (n+2) → E} {y : Fin n → E}

/-- Write two distinct exceptional positions in increasing order. -/
theorem ordered_positions {R : Fin (n+2) → Fin (n+2) → Prop} (hs : ∀ ⦃i j⦄, R i j → R j i)
    {i j : Fin (n+2)} (hne : i ≠ j) (h : R i j) :
    ∃ a b : Fin (n+1), a ≤ b ∧ R a.castSucc b.succ := by
  suffices aux : ∀ u v : Fin (n+2), u < v → R u v →
      ∃ a b : Fin (n+1), a ≤ b ∧ R a.castSucc b.succ by
    exact (lt_or_gt_of_ne hne).elim (fun hl ↦ aux i j hl h) (fun hl ↦ aux j i hl (hs h))
  intro u v huv hr
  obtain ⟨b,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (ne_of_gt (lt_of_le_of_lt (Fin.zero_le u) huv))
  let a : Fin (n+1) := ⟨u.val,by omega⟩
  exact ⟨a,b,Nat.le_of_lt_succ huv,hr⟩

theorem relationTerms_zero_of_mem (x : Fin (n+2) → E) (y : Fin n → E)
    (i : Fin (n+2)) (hi : x i ∈ range y) : p.relationTerms x y i = 0 := by
  obtain ⟨k,hk⟩ := hi
  let z : Fin (n+1) → E := Fin.cons (x i) y
  have he : z k.succ = z 0 := by simpa [z] using hk
  rw [relationTerms,p.repeated _ _ _ (Fin.succ_ne_zero k) he,mul_zero]

theorem null_of_repeated_tail (x : Fin (n+2) → E) (hy : ¬ Function.Injective y) :
    NullFamily (p.relationTerms x y) := by
  have he : p.relationTerms x y = fun _ ↦ 0 := by
    funext i
    have hz : p (Fin.cons (x i) y) = 0 := by
      by_contra hn
      exact hy (Fin.cons_injective_iff.mp (p.injective_of_ne_zero hn)).2
    simp [relationTerms,hz]
  rw [he]
  exact nullFamily_zero

/-- Regardless of the set difference, all deletions other than the
two repeated positions vanish. The remaining terms form an opposite pair. -/
theorem null_of_repeated_long (hx : ¬ Function.Injective x) (y : Fin n → E) :
    NullFamily (p.relationTerms x y) := by
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨i,j,hij,hne⟩ := hx
  obtain ⟨a,b,hab,he⟩ := ordered_positions (R := fun i j ↦ x i = x j)
    (fun _ _ h ↦ h.symm) hne hij
  refine Tract.nullFamily_pair _ (show a.castSucc ≠ b.succ from ne_of_lt (Fin.castSucc_lt_succ_iff.mpr hab))
    (p.relationTerms_pair x y hab ?_) ?_
  · dsimp only
    rw [he]
  intro k hka hkb
  obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq hka.symm
  obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq hkb.symm
  have huv : u ≠ v := by
    intro h
    subst v
    exact (ne_of_lt (Fin.castSucc_lt_succ_iff.mpr hab)) (hu.symm.trans hv)
  rw [relationTerms,p.repeated _ u v huv (by simpa only [Function.comp_apply,hu,hv] using he),
    mul_zero,zero_mul]

end PluckerCoordinates
end Applications.Matroid
