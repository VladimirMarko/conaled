import Applications.Matroid.CoordinateRestriction

/-! # Symmetric exchange for nondegenerate coordinate pairings -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid
open Set
open scoped symmDiff
variable {E : Type*}

/-- Delta-matroid feasibility on a fixed label type. Allowing f = e
permits a single toggle. No equal-size hypothesis is imposed. -/
def IsDeltaMatroid (F : Set E → Prop) : Prop :=
  (∃ S, F S) ∧ ∀ ⦃S T⦄, F S → F T → ∀ e ∈ S ∆ T, ∃ f ∈ S ∆ T, F (S ∆ {e,f})

namespace FieldPlucker
variable {k : Type*} [Field k] [Fintype E] {W : Submodule k (E → k)}
  {S T : Set E} {p x : E → k} {e f : E}
local notation "D" => W.orthogonalBilin (dotProductBilin k k)

omit [Fintype E] in
private theorem same_mask (h : ∀ i ∈ S ∆ T, x i = 0) :
    Sᶜ.indicator x = Tᶜ.indicator x := by
  funext i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs,ht]
  · exact (h i (Or.inl ⟨hs,ht⟩)).symm
  exact h i (Or.inr ⟨ht,hs⟩)

omit [Fintype E] in
private theorem toggle_zero (h : x e = 0) :
    (S ∆ {e})ᶜ.indicator x = Sᶜ.indicator x := by
  apply same_mask
  intro i hi
  have : i = e := by grind
  rwa [this]

/-- Radical vectors before and after toggling one coordinate have
zero product at that coordinate. -/
private theorem toggle_product (hp : p ∈ W) (hx : x ∈ W) (ha : Sᶜ.indicator p ∈ D)
    (hb : (S ∆ {f})ᶜ.indicator x ∈ D) : p f * x f = 0 := by
  have h : dotProduct p ((S ∆ {f})ᶜ.indicator x) - dotProduct x (Sᶜ.indicator p) = 0 :=
    sub_eq_zero.mpr ((show dotProduct p ((S ∆ {f})ᶜ.indicator x) = 0 from hb p hp).trans
      (show dotProduct x (Sᶜ.indicator p) = 0 from ha x hx).symm)
  rw [dotProduct,dotProduct,← Finset.sum_sub_distrib,Finset.sum_eq_single f] at h
  · by_cases hf : f ∈ S <;> simpa [indicator,mem_symmDiff,hf,mul_comm] using h
  · intro i _ hi
    by_cases hs : i ∈ S <;> simp [indicator,hs,hi,mul_comm]
  simp

/-- The first toggle can only create a radical detected by its one
coordinate. Any second toggle seen by that radical kills it. -/
private theorem repair (hs : NondegenerateOff W S) (hp : p ∈ W)
    (ha : (S ∆ {e})ᶜ.indicator p ∈ D) (hf : p f ≠ 0) :
    NondegenerateOff W ((S ∆ {e}) ∆ {f}) := by
  intro x hx hb
  have hz := (mul_eq_zero.mp (toggle_product hp hx ha hb)).resolve_left hf
  rw [toggle_zero hz] at hb
  let z := p e • x - x e • p
  have he : z e = 0 := by simp [z,mul_comm]
  have ho : (S ∆ {e})ᶜ.indicator z ∈ D := by
    rw [show (S ∆ {e})ᶜ.indicator z =
        p e • (S ∆ {e})ᶜ.indicator x - x e • (S ∆ {e})ᶜ.indicator p by
      ext i
      simp only [indicator,mem_compl_iff,Pi.sub_apply,Pi.smul_apply,z]
      split <;> simp]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ ha)
  rw [toggle_zero he] at ho
  have hv := hs z (W.sub_mem (W.smul_mem _ hx) (W.smul_mem _ hp)) ho
  have hxe : x e = 0 := by
    have ht := congrFun hv f
    simp [z,hz,hf] at ht
    exact ht
  rw [toggle_zero hxe] at hb
  exact hs x hx hb

theorem nondegenerateOff_delta (W : Submodule k (E → k)) :
    IsDeltaMatroid (fun S ↦ NondegenerateOff W S) := by
  constructor
  · obtain ⟨S,_,h⟩ := exists_readCoordinates (W ⊓ W.orthogonalBilin (dotProductBilin k k))
    exact ⟨S,nondegenerateOff_of_bijective W S h⟩
  intro S T hs ht e he
  by_cases h : NondegenerateOff W (S ∆ {e})
  · exact ⟨e,he,by simpa using h⟩
  unfold NondegenerateOff at h
  push Not at h
  obtain ⟨p,hp,ha,hn⟩ := h
  have hi : ∃ f ∈ (S ∆ {e}) ∆ T, p f ≠ 0 := by
    by_contra! hz
    rw [same_mask hz] at ha
    exact hn (ht p hp ha)
  obtain ⟨f,hf,hne⟩ := hi
  refine ⟨f,by grind,?_⟩
  have hset : S ∆ {e,f} = (S ∆ {e}) ∆ {f} := by ext; grind
  rw [hset]
  exact repair hs hp ha hne

end FieldPlucker
end Applications.Matroid
