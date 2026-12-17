import Applications.Matroid.CodeState
import Applications.Matroid.CodeMinors

/-! # Complementary state spaces and matroid connectivity -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Function Set Module
variable {k E : Type*} [Field k] (C : Submodule k (E → k)) (S : Set E)

theorem spliceWord_compl (x y : E → k) : spliceWord Sᶜ x y = spliceWord S y x := by
  funext i
  by_cases hi : i ∈ S
  · rw [spliceWord_of_mem S _ _ hi,spliceWord_of_notMem Sᶜ _ _ (not_not.mpr hi)]
  rw [spliceWord_of_notMem S _ _ hi,spliceWord_of_mem Sᶜ _ _ hi]

theorem codeState_ker_compl : (codeState C S).ker = (codeState C Sᶜ).ker := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← map_zero (codeState C S),
    ← map_zero (codeState C Sᶜ),eq_comm (a := codeState C S x),codeState_eq_iff,
    codeState_eq_iff,spliceWord_compl]

/-- Pair the two states occurring on the same word. -/
def complementState : CodeState C S ≃ₗ[k] CodeState C Sᶜ :=
  ((codeState C S).quotKerEquivOfSurjective (codeState_surjective C S)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (codeState_ker_compl C S)).trans
      ((codeState C Sᶜ).quotKerEquivOfSurjective (codeState_surjective C Sᶜ)))

@[simp] theorem complementState_apply (x : C) :
    complementState C S (codeState C S x) = codeState C Sᶜ x := by
  let e := (codeState C S).quotKerEquivOfSurjective (codeState_surjective C S)
  have h : e.symm (codeState C S x) = Submodule.Quotient.mk x :=
    e.symm_apply_eq.mpr rfl
  simp only [complementState,LinearEquiv.trans_apply]
  rw [h,Submodule.quotEquivOfEq_mk]
  rfl

variable [Fintype E]

theorem finrank_codeState_add_shortened :
    finrank k (CodeState C S) + finrank k (shortened C S) = finrank k (puncture C S) := by
  have h := ((shortened C S).submoduleOf (puncture C S)).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (shortened_le C S)).finrank_eq] at h
  exact h

/-- The two dimensions are equal even though the partial words of
a code and its dual need not live in the same projection. -/
theorem finrank_codeState_dual :
    finrank k (CodeState (codeDual C) S) = finrank k (CodeState C S) := by
  let _ := Fintype.ofFinite S
  have h := finrank_codeState_add_shortened (codeDual C) S
  have h₁ := congrArg (fun D : Submodule k (S → k) ↦ finrank k D) (codeDual_puncture C S)
  have h₂ := congrArg (fun D : Submodule k (S → k) ↦ finrank k D) (codeDual_shortened C S)
  rw [finrank_codeDual] at h₁ h₂
  have hle := (puncture C S).finrank_le
  rw [Module.finrank_pi] at hle
  have he := finrank_codeState_add_shortened C S
  omega

theorem finrank_codeState_add :
    finrank k (CodeState C S) + finrank k C =
      finrank k (puncture C S) + finrank k (puncture C Sᶜ) := by
  have h := finrank_codeState_add_shortened C S
  rw [← finrank_puncture_add_shortened S C]
  omega

/-- Connectivity with no additive constant, for the coordinate matroid. -/
theorem finrank_codeState :
    finrank k (CodeState C S) = ((coordinateMatroid C).eRk S).toNat +
      ((coordinateMatroid C).eRk Sᶜ).toNat - (coordinateMatroid C).eRank.toNat := by
  rw [← finrank_puncture,← finrank_puncture,coordinateMatroid_rank,← finrank_codeState_add]
  exact (Nat.add_sub_cancel _ _).symm

end Applications.Matroid.FieldPlucker
