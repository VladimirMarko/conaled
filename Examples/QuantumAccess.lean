import Applications.QuantumSemantics.Erasure
import Examples.EncryptedCloning

/-! Three labelled pairs separate recovery, complete privacy and classical leakage. -/

namespace Examples.QuantumAccess
open QuantumSemantics QuantumSemantics.Encryption QuantumSemantics.Qubit
open Examples.EncryptedCloning
noncomputable section

def mixedSplit := selection (0 : Fin 3) ![true, false]

/-- Observed in order N₀, S₀, S₁, N₂. The hidden word holds N₁ and S₂. -/
theorem mixed_order (b : Bit) (k : Word 3) (w : Word 2) :
    mixedSplit ((b,k),w) = (![k 0, k 1, w 1], ![b, w 0, k 2]) := by
  ext i <;> fin_cases i <;>
    norm_num [mixedSplit, selection, exchange, balanced, sign, join, Fin.insertNth]
  rfl

theorem mixed_bell :
    (decode (signal_unitary (0 : Fin 3))).extend.run
      ((Channel.discard mixedSplit).extend.run ((encode 3).extend.run entangled)) =
        entangled :=
  mixed_recovery _ _ _

theorem two_pair_loss (ρ : Q) (h : ρ.trace = 1) :
    (halves (partner (0 : Fin 2))).run ((encode 2).run ρ) =
      (1/4 : ℂ) • (1 : Operator (Word 2)) := by
  rw [partner_even (by decide), h]
  have hw := normalized 2
  congr 1
  linear_combination hw / 4

/-- Losing N₁ while keeping S₀, N₀, N₂ removes even the Y bit. -/
theorem unrelated_loss :
    (unrelatedLoss (1 : Fin 3) 0).run ((encode 3).run yPlus) =
      (unrelatedLoss (1 : Fin 3) 0).run ((encode 3).run yMinus) :=
  unrelated_constant _ _ (y_states.2.1.trans y_states.2.2.2.symm)

/-- S₀ and the whole key are separately private. S₀ together with N₁ and N₂
distinguishes the two Y eigenstates perfectly but identifies the Z labels. -/
theorem coalition :
    let signalOnly := fun ρ => (Channel.discard (Equiv.refl (Bit × Word 3))).run
      ((selectSignal (0 : Fin 3)).run ((encode 3).run ρ))
    let noiseOnly := fun ρ => (Channel.discard (Equiv.prodComm (Word 3) (Word 3))).run
      ((encode 3).run ρ)
    let joint := fun ρ => (halves (partner (0 : Fin 3))).run ((encode 3).run ρ)
    signalOnly yPlus = signalOnly yMinus ∧ noiseOnly yPlus = noiseOnly yMinus ∧
      expectation (parityEffect 3) (joint yPlus) = 1 ∧
      expectation (parityEffect 3) (joint yMinus) = 0 ∧ joint p0 = joint p1 := by
  have h := partner_readout (by decide : Odd 3) 0
  dsimp only
  refine ⟨?_, ?_, h.1, h.2, halves_collision _⟩
  · rw [signal_private, signal_private, y_states.2.1, y_states.2.2.2]
  · rw [encoded_key, encoded_key, y_states.2.1, y_states.2.2.2]

end
end Examples.QuantumAccess
