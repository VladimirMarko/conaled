import Examples.EncryptedCloning
import Applications.QuantumSemantics.ErasureChannel

/-! Partial transposition separates the Bell state from all finite mixtures
of product states, even with joint coding around independent uses. -/

namespace Examples.EntanglementLoss
open QuantumSemantics QuantumSemantics.Encryption QuantumSemantics.Channel
open Examples.EncryptedCloning Matrix
open scoped ComplexOrder
noncomputable section

theorem bell_not_separable : ¬ QuantumSemantics.Separable entangled := by
  intro hs
  let v : Bit × Bit → ℂ := fun p => if p.1 = p.2 then 0 else if p.1 = 0 then 1 else -1
  have h := hs.partialTranspose_posSemidef.dotProduct_mulVec_nonneg v
  norm_num [dotProduct, mulVec, Fintype.sum_prod_type, v, partialTranspose, entangled,
    Copy.projector, vecMulVec, pair, Qubit.amplitude_complex_sq, Complex.nonneg_iff] at h

variable {m n : ℕ} {F G : Type} [Fintype F] [Fintype G]

theorem partner_loss (j : Fin m) (k : ℕ)
    (e : Channel Bit ((withoutPartner j).batch k).input F)
    (d : Channel ((withoutPartner j).batch k).output Bit G) :
    (d.comp (((withoutPartner j).batch k).map.comp e)).extend.run entangled ≠ entangled :=
  (partner_factor j).no_transmission k e d pair_state.1 bell_not_separable

theorem unrelated_loss (l : Fin (n+2)) (i : Fin (n+1)) (k : ℕ)
    (e : Channel Bit ((withoutOther l i).batch k).input F)
    (d : Channel ((withoutOther l i).batch k).output Bit G) :
    (d.comp (((withoutOther l i).batch k).map.comp e)).extend.run entangled ≠ entangled :=
  (unrelated_factor l i).no_transmission k e d pair_state.1 bell_not_separable

theorem three_pairs :
    let j : Fin 3 := 0
    expectation (parityEffect 3) ((yPreparation j).out true) = 1 ∧
    expectation (parityEffect 3) ((yPreparation j).out false) = 0 ∧
    QuantumSemantics.Separable ((withoutPartner j).extend.run entangled) :=
  ⟨(read_prepared (by decide : Odd 3) 0).1, (read_prepared (by decide : Odd 3) 0).2,
    (partner_factor _).separable pair_state.1⟩

theorem two_pairs :
    let j : Fin 2 := 0
    (withoutPartner j).run yPlus = (withoutPartner j).run yMinus ∧
    QuantumSemantics.Separable ((withoutPartner j).extend.run entangled) ∧
    ¬ QuantumSemantics.Separable ((decode (signal_unitary j)).extend.run
      ((selectSignal j).extend.run ((encode 2).extend.run entangled))) := by
  dsimp only
  refine ⟨?_, (even_factor (by decide : Even 2) 0).separable pair_state.1, ?_⟩
  · rw [withoutPartner, run_comp, run_comp, partner_even (by decide), partner_even (by decide),
      y_states.2.1, y_states.2.2.2]
  · rw [with_reference]
    exact bell_not_separable

end
end Examples.EntanglementLoss
