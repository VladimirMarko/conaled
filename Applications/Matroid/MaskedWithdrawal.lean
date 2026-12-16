import Applications.Matroid.CoordinateSplit

/-! # Simultaneous minima for total changes and withdrawals -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Function Module
open scoped symmDiff
variable {k E : Type*} [Field k] [Fintype E] (W : Submodule k (E → k)) (S T : Set E)
local notation "R" => maskedRadical W S
local notation "P" => eraseCoordinates k S
local notation "K" => R ⊓ LinearMap.ker P
local notation "B" => Submodule.map P R

theorem withdrawal_bound (ht : NondegenerateOff W T) :
    finrank k ↥(K) ≤ (S \ T).ncard :=
  finrank_le_ncard_of_read _ _ (injective_read_inside (injective_read_of_feasible S ht))

theorem closest_min_withdrawal_iff :
    ((NondegenerateOff W T ∧ (S ∆ T).ncard = finrank k R) ∧ (S \ T).ncard = finrank k ↥(K)) ↔
    Bijective (readCoordinates K (S \ T)) ∧ Bijective (readCoordinates B (T \ S)) := by
  rw [← bijective_read_iff_closest,bijective_read_split]

/-- Any two coordinate bases give a target. Its differences with S
recover both inputs, so the target is uniquely determined. -/
theorem combine_coordinate_bases {A C : Set E}
    (ha : Bijective (readCoordinates K A)) (hc : Bijective (readCoordinates B C)) :
    ∃! T, (S \ T = A ∧ T \ S = C) ∧
      (NondegenerateOff W T ∧ (S ∆ T).ncard = finrank k R) ∧ (S \ T).ncard = finrank k ↥(K) := by
  have hi : A ⊆ S := read_subset_of_support ha.2 fun _ hx ↦ (mem_ker_eraseCoordinates S).mp hx.2
  have ho : C ⊆ Sᶜ := by
    apply read_subset_of_support hc.2
    rintro _ ⟨x,hx,rfl⟩ i h
    by_contra hn
    exact h (by simp [eraseCoordinates,notMem_compl_iff.mp hn])
  let T := (S \ A) ∪ C
  have he : S \ T = A := by ext; unfold T; grind
  have hf : T \ S = C := by ext; unfold T; grind
  refine ⟨T,⟨⟨he,hf⟩,?_⟩,?_⟩
  · rw [closest_min_withdrawal_iff,he,hf]
    exact ⟨ha,hc⟩
  rintro U ⟨⟨hu,hv⟩,_⟩
  ext
  grind

theorem exists_closest_min_withdrawal :
    ∃ T, (NondegenerateOff W T ∧ (S ∆ T).ncard = finrank k R) ∧ (S \ T).ncard = finrank k ↥(K) := by
  obtain ⟨A,_,ha⟩ := exists_readCoordinates K
  obtain ⟨C,_,hc⟩ := exists_readCoordinates B
  obtain ⟨T,ht,_⟩ := combine_coordinate_bases W S ha hc
  exact ⟨T,ht.2⟩

theorem least_withdrawal :
    IsLeast {n | ∃ T, (S \ T).ncard = n ∧ NondegenerateOff W T} (finrank k ↥(K)) := by
  obtain ⟨T,⟨ht,_⟩,he⟩ := exists_closest_min_withdrawal W S
  refine ⟨⟨T,he,ht⟩,?_⟩
  rintro _ ⟨U,rfl,hu⟩
  exact withdrawal_bound W S U hu

end Applications.Matroid.FieldPlucker
