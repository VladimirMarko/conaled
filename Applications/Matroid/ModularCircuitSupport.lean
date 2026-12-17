import Applications.Matroid.CircuitUnionHeight
import Applications.Matroid.SignatureRatios

/-! # Ordinary support recovery from modular pairs -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Set Function CircuitUnion

namespace CircuitUnion
variable {E : Type*} {P : Set E → Prop} {U V : Set E} {n : ℕ}

private theorem two_below (h : Chain P U (n+2)) :
    ∃ C D, P C ∧ P D ∧ C ≠ D ∧ C ∪ D ⊆ U := by
  cases h with
  | @step W _ _ h hs hu =>
    cases h with
    | step _ ht hw =>
      obtain ⟨x,hx,_⟩ := exists_of_ssubset ht
      obtain ⟨y,hy,hn⟩ := exists_of_ssubset hs
      obtain ⟨C,hc,_,hcw⟩ := hw x hx
      obtain ⟨D,hd,hyd,hdu⟩ := hu y hy
      exact ⟨C,D,hc,hd,by rintro rfl; exact hn (hcw hyd),
        union_subset (hcw.trans hs.1) hdu⟩

/-- Above height two there is a pair with strictly smaller union. -/
private theorem smaller_pair (h : Chain P U n) (hn : 2 < n) :
    ∃ C D, P C ∧ P D ∧ C ≠ D ∧ C ∪ D ⊂ U := by
  cases h with
  | empty => omega
  | @step W _ m h hs _ =>
    obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
    obtain ⟨C,D,hc,hd,he,hs'⟩ := two_below h
    exact ⟨C,D,hc,hd,he,ssubset_of_subset_of_ssubset hs' hs⟩

variable [Finite E] (P)
  (hne : ∀ ⦃C⦄, P C → C.Nonempty)
  (anti : ∀ ⦃C D⦄, P C → P D → C ⊆ D → C = D)
  (pair : ∀ ⦃C D e⦄, P C → P D → C ≠ D → e ∈ C ∩ D → Height P (C ∪ D) 2 →
    ∃ K, P K ∧ K ⊆ (C ∪ D) \ {e})

include hne anti pair in
theorem eliminate {C D : Set E} {e : E} (hc : P C) (hd : P D)
    (he : C ≠ D) (hx : e ∈ C ∩ D) : ∃ K, P K ∧ K ⊆ (C ∪ D) \ {e} := by
  have hf := Set.toFinite (C ∪ D)
  have ht : Chain P (C ∪ D) 2 :=
    .step (.step .empty (empty_ssubset.mpr (hne hc)) (covered hc))
      ⟨subset_union_left,fun h => he (anti hd hc (subset_union_right.trans h)).symm⟩
      ((covered hc).union (covered hd))
  by_cases hb : ∀ ⦃n⦄, Chain P (C ∪ D) n → n ≤ 2
  · exact pair hc hd he hx ⟨ht,hb⟩
  push Not at hb
  obtain ⟨n,h,hn⟩ := hb
  obtain ⟨A,B,ha,hb',hab,hs⟩ := smaller_pair h hn
  by_cases hy : e ∈ A ∩ B
  · obtain ⟨K,hk,hK⟩ := eliminate ha hb' hab hy
    exact ⟨K,hk,hK.trans (sdiff_subset_sdiff_left hs.1)⟩
  have := hs.1
  by_cases heA : e ∈ A
  · exact ⟨B,hb',by grind⟩
  exact ⟨A,ha,by grind⟩
termination_by (C ∪ D).ncard
decreasing_by exact ncard_lt_ncard hs hf

def presentation : CircuitEliminationPresentation E where
  ground := univ
  finite_ground := toFinite _
  IsCircuit := P
  subset_ground _ := subset_univ _
  nonempty hc := hne hc
  antichain hc hd := anti hc hd
  eliminate hc hd := eliminate P hne anti pair hc hd

end CircuitUnion

variable {F E : Type*} [CommGroupWithZero F] {X : Set (E → F)} {M : _root_.Matroid E}

/-- Primitive vector axioms before imposing any elimination rule. -/
structure CircuitFamily (X : Set (E → F)) : Prop where
  nonzero : ∀ u ∈ X, (support u).Nonempty
  scale : ∀ u ∈ X, ∀ a : Fˣ, (fun i => a.val * u i) ∈ X
  minimal : ∀ u ∈ X, ∀ v ∈ X, support u ⊆ support v → ∃ a : Fˣ, u = fun i => a.val * v i

theorem IsSignature.family (h : IsSignature M.IsCircuit X) : CircuitFamily X where
  nonzero _ hu := ((h.supports _).mp (mem_image_of_mem support hu)).nonempty
  scale := h.scale
  minimal _ hu _ hv hs := h.proportional _ hu _ hv
    (((h.supports _).mp (mem_image_of_mem support hu)).eq_of_subset_isCircuit
      ((h.supports _).mp (mem_image_of_mem support hv)) hs)

namespace CircuitFamily

def IsSupport (X : Set (E → F)) (C : Set E) : Prop := C ∈ support '' X

theorem nonempty (h : CircuitFamily X) {C : Set E} (hc : IsSupport X C) : C.Nonempty := by
  obtain ⟨u,hu,rfl⟩ := hc
  exact h.nonzero u hu

theorem antichain (h : CircuitFamily X) {C D : Set E} (hc : IsSupport X C)
    (hd : IsSupport X D) (hs : C ⊆ D) : C = D := by
  obtain ⟨u,hu,rfl⟩ := hc
  obtain ⟨v,hv,rfl⟩ := hd
  obtain ⟨a,ha⟩ := h.minimal _ hu _ hv hs
  rw [ha]
  ext; simp [mem_support,a.ne_zero]

end CircuitFamily
end Applications.Matroid
