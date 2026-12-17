import Applications.Matroid.CodeProjection

/-! # Puncturing and shortening are interchanged by the dot-product annihilator -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Set Function Module
variable {k E : Type*} [Field k] [Fintype E]

/-- Dual code for the ordinary bilinear dot product. -/
abbrev codeDual (C : Submodule k (E → k)) := C.orthogonalBilin (dotProductBilin k k)

variable (C : Submodule k (E → k))

@[simp] theorem codeDual_twice : codeDual (codeDual C) = C :=
  RankSubspace.dual_dual_val (⟨C,rfl⟩ : RankSubspace k E (finrank k C))

theorem finrank_codeDual : finrank k (codeDual C) = Fintype.card E - finrank k C :=
  (RankSubspace.dual (⟨C,rfl⟩ : RankSubspace k E (finrank k C))).property

variable (S : Set E) [Fintype S]

theorem dotProduct_extendWord (x : E → k) (y : S → k) :
    dotProduct (x ∘ Subtype.val) y = dotProduct x (extendWord S y) := by
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro i hi
    rw [Subtype.range_val] at hi
    rw [extendWord_zero _ _ hi,mul_zero]
  intro i
  rw [extendWord_val]
  rfl

theorem codeDual_puncture : codeDual (puncture C S) = shortened (codeDual C) S := by
  ext y
  rw [mem_shortened]
  constructor
  · intro h x hx
    exact (dotProduct_extendWord S x y).symm.trans (h _ ((mem_puncture C S).mpr ⟨x,hx,rfl⟩))
  intro h z hz
  obtain ⟨x,hx,rfl⟩ := (mem_puncture C S).mp hz
  exact (dotProduct_extendWord S x y).trans (h x hx)

theorem codeDual_shortened : codeDual (shortened C S) = puncture (codeDual C) S := by
  rw [← codeDual_twice C,← codeDual_puncture,codeDual_twice,codeDual_twice]

end Applications.Matroid.FieldPlucker
