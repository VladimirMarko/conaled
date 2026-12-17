import Applications.Matroid.SignatureTransport
import Examples.MatroidSignatureRatios

/-! # Signature reconstruction on parallel labels, a loop and empty blocks -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidSignatureRecovery
open Applications.Matroid PluckerCoordinates WeakSignatures MatroidSignedComplement
  MatroidSignatureRatios Function

/-- Integration determines the original line. The recovered circuit
has opposite signs on the two parallel elements. -/
theorem parallel_sign :
    ∃ p : PluckerCoordinates ℚ Pair 1, p.cocircuitVectors = parallel.cocircuitVectors ∧
      p.circuitVectors (Equiv.refl Pair) = parallel.circuitVectors (Equiv.refl Pair) ∧
      let q := p.signedComplement (Equiv.refl Pair)
      q (update Sum.inr 0 (Sum.inl 0)) / q Sum.inr = -1 := by
  let S := ofCoordinates (Equiv.refl Pair) parallel parallel_weak
  obtain ⟨p,h⟩ := S.pair.exists_ratios S.rank
  obtain ⟨hx,hy⟩ := S.pair.families (Equiv.refl Pair) S.ground h
  refine ⟨p,hy,hx,?_⟩
  obtain ⟨u,rfl⟩ := h.unique S.ground S.cocircuit (HasRatios.of_weak parallel_weak)
  dsimp only
  rw [signedComplement_scale,scale_apply,scale_apply,mul_div_mul_left _ _ u.ne_zero]
  exact parallel_ratio

/-- Replacing the sole basis label by a loop gives zero, although
there is no such edge in the integration graph. -/
theorem failed_exchange :
    ∃ p : PluckerCoordinates ℚ Pair 1, p.cocircuitVectors = loopLine.cocircuitVectors ∧
      p Sum.inl ≠ 0 ∧ p (update Sum.inl 0 (Sum.inr 0)) = 0 := by
  have hp : loopLine.Weak := (rankOne_strong _ _).weak
  let S := ofCoordinates (Equiv.refl Pair) loopLine hp
  obtain ⟨p,h⟩ := S.pair.exists_ratios S.rank
  refine ⟨p,h.cocircuits S.ground S.cocircuit,?_⟩
  obtain ⟨u,rfl⟩ := h.unique S.ground S.cocircuit (HasRatios.of_weak hp)
  simp [loopLine,rankOne,u.ne_zero]

theorem rank_zero (s : ℕ) :
    let a := Equiv.refl (Fin 0 ⊕ Fin s)
    let P := WeakCoefficientMatroid.mk (rankZero (F := ℚ) (E := Fin 0 ⊕ Fin s))
      rankZero_strong.weak
    (weak a P).cocircuits = ∅ ∧ (weak a).symm (weak a P) = P := by
  refine ⟨Set.eq_empty_of_forall_notMem ?_,Equiv.symm_apply_apply _ _⟩
  rintro _ ⟨_,_,i,_⟩
  exact Fin.elim0 i

theorem full_rank (r : ℕ) :
    let a := Equiv.refl (Fin 0 ⊕ Fin r)
    let b := Equiv.sumComm (Fin r) (Fin 0)
    let P := StrongCoefficientMatroid.mk ((rankZero (F := ℚ)).signedComplement a)
      (rankZero_strong.signedComplement a)
    (strong b P).val.circuits = ∅ ∧ (strong b).symm (strong b P) = P := by
  refine ⟨Set.eq_empty_of_forall_notMem ?_,Equiv.symm_apply_apply _ _⟩
  rintro _ ⟨_,_,i,_⟩
  exact Fin.elim0 i

theorem empty (S : WeakSignatures ℚ (Fin 0 ⊕ Fin 0) 0) :
    S.circuits = ∅ ∧ S.cocircuits = ∅ := by
  obtain ⟨P,rfl⟩ := (weak (Equiv.refl _)).surjective S
  induction P using Quotient.inductionOn with
  | _ p =>
    constructor <;> apply Set.eq_empty_of_forall_notMem <;> rintro _ ⟨_,_,i,_⟩ <;> exact Fin.elim0 i

end Examples.MatroidSignatureRecovery
