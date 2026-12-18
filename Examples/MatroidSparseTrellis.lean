import Applications.Matroid.TrellisSparseBounds

/-! # Arbitrary distance on both sides with a strict optimal work separation -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidSparseTrellis
open Applications.Matroid FieldPlucker FieldPlucker.CodeTrellis SyndromeDecoder
open TrellisOrder TrellisOrder.Cloud TrellisOrder.Cloud.Sparse

private theorem nonzero {E : Type} [Fintype E] {m : ℕ} (p : Fin m ≃ E)
    (C : Submodule Bit (E → Bit)) (h : 0 < orderWidth p C) : C ≠ ⊥ := by
  rintro rfl
  apply h.not_ge
  apply Finset.sup_le
  intro i _
  let S := beforeCut p i
  let D : Submodule Bit (E → Bit) := ⊥
  have : Subsingleton (CodeState D S) := Function.Surjective.subsingleton (codeState_surjective D S)
  exact (finrank_codeState D S).symm.trans_le (Module.finrank_zero_of_subsingleton.le)

/-- Neither weight bound is vacuous. The two optima exist and the
comparison holds for every layout and every choice of signed fees. -/
theorem separation (d k : ℕ) :
    ∃ (n : ℕ) (S : Finset (Vec n)),
      let C := dependencySpace (col S)
      C ≠ ⊥ ∧ codeDual C ≠ ⊥ ∧
      (∀ w ∈ C, w ≠ 0 → d ≤ (Function.support w).ncard) ∧
      (∀ w ∈ codeDual C, w ≠ 0 → d ≤ (Function.support w).ncard) ∧
      Gap (col S) n k := by
  obtain ⟨n,S,j,hj,g,hp,hq⟩ := unbounded d (k+1)
  obtain ⟨p,ha⟩ := g.lower
  obtain ⟨q,hb⟩ := g.upper
  have he := (g.ratio p q ha hb).1
  have hw : 0 < orderWidth q.symm (dependencySpace (col S)) := by omega
  refine ⟨n,S,nonzero _ _ hw,nonzero q.symm _ (by rwa [orderWidth_dual]),hp,hq,
    g.minimum,g.lower,g.upper,?_⟩
  intro u v hu hv
  obtain ⟨he,hr⟩ := g.ratio u v hu hv
  exact ⟨he,fun a f => lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : k ≤ j)) (hr a f)⟩

/-- At minimum width 16384 a factor over 4096 and distances at least 42 coexist. -/
example :
    ∃ S : Finset (Vec 16384), S.card ≤ 4096^7 ∧ Gap (col S) 16384 4096 ∧
      (∀ w ∈ dependencySpace (col S), w ≠ 0 → 42 < (Function.support w).ncard) ∧
      ∀ w ∈ codeDual (dependencySpace (col S)), w ≠ 0 → 42 ≤ (Function.support w).ncard :=
  sparse_gap (a := 12) (d := 42) (by decide) (by decide) (by decide)

end Examples.MatroidSparseTrellis
