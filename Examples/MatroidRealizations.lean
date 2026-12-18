import Applications.Matroid.TrainProfile
import Applications.Matroid.KapranovRank
import Examples.MatroidCodeTrellis
import Examples.MatroidTrellisProduct

/-! # Three realizations of the live states of a code -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidRealizations
open Applications.Matroid FieldPlucker CodeLanguage TrellisOrder Cloud Cloud.Sparse
open MatroidCodeTrellis
open scoped Classical

theorem repetition_vertices : CodeTrellis.vertices order repetition = 4 := by
  have h (i : Fin 3) (hi : i = 0 ∨ i = Fin.last 2) :
      Nat.card ((CodeTrellis.canonical order repetition).State i) = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨CodeTrellis.endpoints order repetition i hi,⟨codeState repetition _ 0⟩⟩
  rw [CodeTrellis.vertices,Fin.sum_univ_three,h 0 (.inl rfl),two_states,h 2 (.inr rfl)]

theorem five_states : Nat.card (States order repetition) = 5 := by
  rw [state_count,repetition_vertices]

example {A : Type} [Finite A] (m : LanguageDerivatives.Machine Bit A) (s : A)
    (h : ∀ w, m.run s w = true ↔ w ∈ language order repetition) : 5 ≤ Nat.card A :=
  five_states.symm.trans_le (minimal order repetition m s h)

example (x : Fin 2 → Bit) :
    (machine order repetition).run (start order repetition) (word order x) = true ↔ x 0 = x 1 := by
  rw [recognizes,mem_language,repetition_iff]

example (x : Fin 2 → Bit) :
    (train order repetition Bit).contract order x = if x 0 = x 1 then 1 else 0 := by
  rw [train_contract]
  simp only [codeTensor,repetition_iff]

example : (train order repetition ℕ).contract order = codeTensor repetition ℕ :=
  train_contract order repetition ℕ

example (F : Type) [Field F] (T : TensorTrain F 2)
    (h : T.contract order = codeTensor repetition F) :
    2 ≤ Nat.card (T.Bond 1) :=
  two_states.symm.trans_le (simultaneous order repetition F T h 1)

theorem attained_two : IsLeast (liftRanks ℚ (hammingMatrix repetition first)) 2 := by
  have h : Nat.card (CodeState repetition first) = 2 := two_states
  exact (congrArg (IsLeast (liftRanks ℚ (hammingMatrix repetition first))) h).mp
    (hamming_lifts ℚ repetition first)

/-- Cancellation obstructs the unit-coefficient construction. This check
makes no claim about the best possible lift in characteristic two. -/
example : (monomial Bit 0 + monomial Bit 0).orderTop = ⊤ := by
  rw [HahnSeries.orderTop_eq_top]
  change HahnSeries.single (0 : ℝ) (1 : Bit) + HahnSeries.single 0 1 = 0
  rw [← HahnSeries.single_add,show (1 : Bit) + 1 = 0 by decide,map_zero]

/-- Length zero has a single boundary bond and two language derivatives. -/
example (C : Submodule Bit (Fin 0 → Bit)) :
    Nat.card (States (Equiv.refl _) C) = 2 ∧
    (train (Equiv.refl _) C ℚ).contract (Equiv.refl _) = codeTensor C ℚ := by
  refine ⟨?_,train_contract _ _ _⟩
  have h : Nat.card ((CodeTrellis.canonical (Equiv.refl _) C).State 0) = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨CodeTrellis.endpoints _ C 0 (.inl rfl),⟨codeState C _ 0⟩⟩
  rw [state_count,CodeTrellis.vertices,Fin.sum_univ_one,h]

/-- The bond optimum ranges over arbitrary trains and all orders. The
Kapranov optimum permits independent lifts at the individual cuts. -/
theorem separation (d k : ℕ) :
    ∃ (n : ℕ) (S : Finset (Vec n)),
      let C := dependencySpace (col S)
      MatroidTrellisProduct.Distances d C ∧
      (∀ (F : Type) [Field F], DoubledGap (Realization.peak (C := C) (F := F))
        Realization.total (2^n) k) ∧
      ∀ (K : Type) [Field K] [CharZero K],
        ProfileGap (fun A => kapranovRank K (hammingMatrix C A)) n k := by
  obtain ⟨n,S,h,_,_,g⟩ := MatroidTrellisProduct.simultaneous d (2*k)
  exact ⟨n,S,h,fun F _ => Realization.gap F g,
    fun K _ _ => g.profile _ (fun A => kapranovRank_hamming K _ A)⟩

end Examples.MatroidRealizations
