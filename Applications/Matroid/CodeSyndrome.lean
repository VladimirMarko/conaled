import Applications.Matroid.CodeState

/-! # A state represented by a partial syndrome -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
variable {k E V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (C : Submodule k (E → k)) (S : Set E) (H : (E → k) →ₗ[k] V)

/-- Apply the checks to the contribution from S alone. The domain
restricts to prefixes admitting a completion. -/
def partialSyndrome : puncture C S →ₗ[k] V :=
  H.comp ((extendWord S).comp (puncture C S).subtype)

theorem partialSyndrome_ker (h : H.ker = C) :
    (partialSyndrome C S H).ker = (shortened C S).submoduleOf (puncture C S) := by
  ext x
  change H (extendWord S x.val) = 0 ↔ x.val ∈ shortened C S
  rw [mem_shortened,← LinearMap.mem_ker,h]

/-- Redundant checks are allowed. Only syndromes reachable by a valid
word contribute states. -/
def syndromeEquiv (h : H.ker = C) :
    CodeState C S ≃ₗ[k] (partialSyndrome C S H).range :=
  (Submodule.quotEquivOfEq _ _ (partialSyndrome_ker C S H h).symm).trans
    (partialSyndrome C S H).quotKerEquivRange

@[simp] theorem syndromeEquiv_apply (h : H.ker = C) (x : puncture C S) :
    (syndromeEquiv C S H h (prefixState C S x)).val = H (extendWord S x.val) := by
  simp only [syndromeEquiv,LinearEquiv.trans_apply,prefixState,Submodule.mkQ_apply,
    Submodule.quotEquivOfEq_mk]
  rfl

theorem syndrome_compl (h : H.ker = C) (x : C) :
    (syndromeEquiv C Sᶜ H h (codeState C Sᶜ x)).val =
      -(syndromeEquiv C S H h (codeState C S x)).val := by
  have hx : H x.val = 0 := LinearMap.mem_ker.mp (h.symm ▸ x.property)
  rw [← split_word S x.val,map_add] at hx
  exact eq_neg_of_add_eq_zero_right hx

end Applications.Matroid.FieldPlucker
