import Applications.Matroid.ConformalVectors
import Applications.Matroid.DependencyDecomposition

/-! # Sign-compatible decomposition of ordered field dependencies -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set Function Coefficients.SignTract
variable {k E : Type*} [Field k] {x : E → k} {W : Submodule k (E → k)}

theorem MinimalVector.smul {a : k} (ha : a ≠ 0) (hx : MinimalVector W x) :
    MinimalVector W (a • x) :=
  ⟨W.smul_mem a hx.1,by rw [support_const_smul_of_ne_zero _ _ ha]; exact hx.2⟩

variable [LinearOrder k] [IsStrictOrderedRing k]

/-- Both the minimal summand and the remainder conform to the input. -/
theorem conformal_split (hx : x ∈ W) (hf : (support x).Finite) (hn : x ≠ 0) :
    ∃ y, MinimalVector W y ∧ Conformal y x ∧ Conformal (x - y) x ∧
      support (x - y) ⊂ support x := by
  obtain ⟨y,hy,hc⟩ := exists_conformal_minimal hx hf hn
  obtain ⟨e,he⟩ := support_nonempty_iff.mpr hy.ne_zero
  obtain ⟨a,ha,hr,hs⟩ := exists_conformal_step hf hc.subset ⟨e,hc e he⟩
  exact ⟨a • y,hy.smul ha.ne',hc.smul ha,hr,hs⟩

/-- Finitely supported vectors admit decompositions with no cancellation
at any label. The ambient label type can be infinite. -/
theorem conformal_decomposition (hx : x ∈ W) (hf : (support x).Finite) :
    ∃ l : List (E → k), l.sum = x ∧ l.length ≤ (support x).ncard ∧
      ∀ y ∈ l, MinimalVector W y ∧ Conformal y x := by
  induction h : (support x).ncard using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : x = 0
    · exact ⟨[],by simp [hn]⟩
    obtain ⟨y,hy,hc,hr,ht⟩ := conformal_split hx hf hn
    obtain ⟨l,hl,hlength,hw⟩ := ih _ (h ▸ ncard_lt_ncard ht hf)
      (W.sub_mem hx hy.1) (hf.subset ht.subset) rfl
    refine ⟨y :: l,by rw [List.sum_cons,hl,add_sub_cancel],?_,?_⟩
    · exact Nat.succ_le_of_lt (lt_of_le_of_lt hlength (h ▸ ncard_lt_ncard ht hf))
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact ⟨hy,hc⟩
    exact ⟨(hw z hm).1,(hw z hm).2.trans hr⟩

theorem signed_dependencies {r : ℕ} [Fintype E] (v : E → Fin r → k) (hv : ∃ b, minor v b ≠ 0)
    (hx : x ∈ dependencySpace v) :
    ∃ l : List (E → k), l.sum = x ∧ l.length ≤ (support x).ncard ∧
      ∀ y ∈ l, y ∈ dependencySpace v ∧ (columnMatroid v hv).IsCircuit (support y) ∧
        ∀ i ∈ support y, signMap k (y i) = signMap k (x i) := by
  obtain ⟨l,he,hn,h⟩ := conformal_decomposition hx (toFinite _)
  refine ⟨l,he,hn,fun y hy ↦ ?_⟩
  obtain ⟨hm,hc⟩ := h y hy
  exact ⟨hm.1,((minimalVector_iff v hv y).mp hm).2,conformal_iff_sign.mp hc⟩

end Applications.Matroid.FieldPlucker
