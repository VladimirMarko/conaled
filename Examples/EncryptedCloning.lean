import Applications.QuantumSemantics.Iteration

/-! Two Bell pairs, two parallel packets and a three-level tree. -/

namespace Examples.EncryptedCloning
open QuantumSemantics QuantumSemantics.Encryption QuantumSemantics.Qubit Matrix
open scoped ComplexOrder Kronecker
noncomputable section

def pair : Bit × Bit → ℂ := fun p => if p.1 = p.2 then amplitude else 0
def entangled := Copy.projector pair

theorem pair_norm : star pair ⬝ᵥ pair = 1 := by
  simp [dotProduct, pair, Fintype.sum_prod_type, amplitude_complex_sq]

theorem pair_state : IsState entangled := by
  refine ⟨(Copy.positive (Copy.adjoint pair) (Copy.square pair_norm)).1, ?_⟩
  rw [entangled, Copy.projector, trace_vecMulVec, dotProduct_comm, pair_norm]
  simp

/-- The coefficient matrix of this pure state has rank greater than one. -/
theorem not_product (u v : Bit → ℂ) : pair ≠ fun p => u p.1 * v p.2 := by
  intro h
  have he : pair (0,0) * pair (1,1) = pair (0,1) * pair (1,0) := by rw [h]; ring
  norm_num [pair, amplitude_complex_sq] at he

theorem unknown (j : Fin 2) (ρ : Q) :
    (decode (signal_unitary j)).run ((selectSignal j).run ((encode 2).run ρ)) = ρ := by
  rw [← access_signal, recover]

theorem with_reference :
    (decode (signal_unitary (0 : Fin 2))).extend.run
      ((selectSignal (0 : Fin 2)).extend.run ((encode 2).extend.run entangled)) = entangled :=
  selected_recovery _ _

theorem both_packets :
    (decode (signal_unitary (0 : Fin 2))).extend.run
      (Channel.swap ((decode (signal_unitary (1 : Fin 2))).extend.run
        (parallel (signal (0 : Fin 2)) (signal (1 : Fin 2)) entangled))) = entangled :=
  parallel_recovery _ _ _

def path : Encryption.Path 1 3 := ![some 0, none, some 1]

theorem three_levels :
    liftBlocks (unwind (by decide) path) (liftBlocks (selectTree path) (whole 1 3 entangled)) =
      entangled :=
  tree_recovery _ _ _

theorem resources :
    Fintype.card (Encryption.Path 1 3) = 27 ∧ 2 * (tree 1 3).gates = 26 ∧
      Fintype.card (Fin 3 × Fin 2) = 6 := by
  rw [leaves, tree_calls, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  decide

theorem after_recovery (j : Fin 2) :
    let f := fun ρ => (decode (signal_unitary j)).run ((selectSignal j).run ((encode 2).run ρ))
    (∀ i, (conjugate (zMeasurement.kraus i) (f plus)).trace.re =
      (conjugate (zMeasurement.kraus i) (f mixed)).trace.re) ∧ f plus ≠ f mixed := by
  simp only [unknown]
  exact ⟨equal_z_statistics, plus_ne_mixed⟩

theorem zero_and_plus {E : Type} [Fintype E]
    (d : Channel (Word 2 × Word 2) (Bit × Bit) E)
    (hz : d.run ((encode 2).run p0) = p0 ⊗ₖ p0)
    (hp : d.run ((encode 2).run plus) = plus ⊗ₖ plus) : False := by
  let u : Bit → ℂ := ![1,0]
  let v : Bit → ℂ := fun _ => amplitude
  have h0 : Copy.projector u = p0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Copy.projector, u, p0]
  have h1 : Copy.projector v = plus := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Copy.projector, vecMulVec, v, plus, amplitude_complex_sq]
  apply no_two_outputs d u v
  · simp [u, dotProduct]
  · simp [v, dotProduct, amplitude_complex_sq]
  · norm_num [u, v, dotProduct, amplitude_complex_sq, Complex.lt_def]
  · norm_num [u, v, dotProduct, amplitude_complex_sq, Complex.lt_def]
  · rw [← h0] at hz; exact hz
  · rw [← h1] at hp; exact hp

theorem classical_zero :
    Copy.duplicate Bit * p0 * (Copy.duplicate Bit)ᴴ = p0 ⊗ₖ p0 := by
  have h : p0 = diagonal (Pi.single (0 : Bit) (1 : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [p0]
  rw [h, Copy.classical_copy]

end
end Examples.EncryptedCloning
