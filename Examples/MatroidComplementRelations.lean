import Applications.Matroid.ComplementRelations
import Applications.Matroid.FourPointTract
import Applications.Matroid.UniformObstruction

/-! # Moving three nonzero terms and preserving a weak example -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidComplementRelations
open Applications.Matroid PluckerCoordinates SignedComplement Coefficients FourPoint Equiv

def reference : (Fin 2 ⊕ Fin 2) ≃ Fin 4 := finSumFinEquiv
def original : (Fin 3 ⊕ Fin 1) ≃ Fin 4 := finSumFinEquiv
def reverse : Perm (Fin 3) := Equiv.swap 0 2
def reordered : (Fin 1 ⊕ Fin 3) ≃ Fin 4 :=
  (Equiv.sumComm _ _).trans ((reverse.sumCongr 1).trans original)

variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] (z : NullPair F)

private theorem nonzero (x : Fin 2 → Fin 4) (h : Function.Injective x) :
    z.coords x ≠ 0 := by
  have he : x = ![x 0,x 1] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact z.full _ _ (h.ne (by decide))

/-- Every ordered null pair gives three nonzero products. The complementary
relation reverses the first and last terms and scales all three together. -/
theorem three_products :
    let f := z.coords.relationTerms (original ∘ Sum.inl) (original ∘ Sum.inr)
    let g := (z.coords.signedComplement reference).relationTerms
      (reordered ∘ Sum.inr) (original ∘ Sum.inr)
    NullFamily g ∧ (∀ i, f i ≠ 0) ∧ ∃ u : Fˣ, ∀ i, g i = u.val * f (reverse i) := by
  refine ⟨z.strong.signedComplement reference _ _, ?_, ?_⟩
  · intro i
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ Tract.epsilon_ne_zero)
      (nonzero z _ ((original.injective.comp Sum.inl_injective).comp
        Fin.succAbove_right_injective))) (nonzero z _ ?_)
    rw [Fin.cons_injective_iff]
    exact ⟨by simp [Set.mem_range],original.injective.comp Sum.inr_injective⟩
  · obtain ⟨u,h⟩ := matching_terms z.coords reference reordered original
    exact ⟨u,fun i => h i (reverse i) rfl⟩

theorem repeated :
    NullFamily ((z.coords.signedComplement reference).relationTerms ![0,1,0] ![3]) :=
  z.strong.signedComplement reference _ _

theorem empty_ground :
    ((rankZero (F := ℚ)).signedComplement (Equiv.refl (Fin 0 ⊕ Fin 0))).Strong :=
  rankZero_strong.signedComplement _

theorem zero_to_full :
    ((rankZero (F := ℚ)).signedComplement (Equiv.refl (Fin 0 ⊕ Fin 2))).Strong :=
  rankZero_strong.signedComplement _

theorem full_to_zero :
    ((rankOne (fun _ : Fin 1 ⊕ Fin 0 => (1 : ℚ)) ⟨Sum.inl 0,one_ne_zero⟩).signedComplement
      (Equiv.refl _)).Strong :=
  (rankOne_strong _ _).signedComplement _

local instance : Fact (2 ≤ 2 + 1) := ⟨by decide⟩

open CountingTract in
/-- Six labels over the counting tract of bound three. The dual still
satisfies exchange and all triples but fails the four-product relation. -/
theorem weak_only (a : (Fin 3 ⊕ Fin 3) ≃ Labels 2) :
    ((obstruction 2).signedComplement a).Weak ∧ ¬ ((obstruction 2).signedComplement a).Strong := by
  refine ⟨(CountingTract.weak (m := 2+1) (by decide) (CountingTract.full (n := 2))).signedComplement a, fun h => ?_⟩
  exact CountingTract.failure ((CountingTract.full (n := 2)).signedComplement a) Sum.inl_injective Sum.inr_injective
    (by rw [index_size]; decide) (h Sum.inl Sum.inr)

end Examples.MatroidComplementRelations
