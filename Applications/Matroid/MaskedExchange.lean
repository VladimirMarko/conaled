import Applications.Matroid.MaskedDistance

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

theorem nondegenerateOff_delta (W : Submodule k (E → k)) :
    IsDeltaMatroid (fun S ↦ NondegenerateOff W S) := by
  constructor
  · obtain ⟨S,_,h⟩ := exists_readCoordinates (W ⊓ W.orthogonalBilin (dotProductBilin k k))
    exact ⟨S,nondegenerateOff_of_bijective W S h⟩
  intro S T hs ht e he
  by_cases h : NondegenerateOff W (S ∆ {e})
  · exact ⟨e,he,by simpa using h⟩
  obtain ⟨f,hf,hd⟩ := exists_decreasing_toggle h ht
  have hb := (least_distance W (S ∆ {e})).2 ⟨S,rfl,hs⟩
  rw [symmDiff_symmDiff_self',ncard_singleton] at hb
  refine ⟨f,by grind,?_⟩
  have hset : S ∆ {e,f} = (S ∆ {e}) ∆ {f} := by ext; grind
  rw [hset]
  apply (nondegenerateOff_iff_finrank_zero _ _).mpr
  omega

end FieldPlucker
end Applications.Matroid
