import Reversal
import ReverseMath.OmegaModel.Separation
import ReverseMath.Deduction.Calculus

/-! Failure of unrestricted compactness for the model of computable sets. -/
namespace ReverseMath.Monitor
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Model (REC)

theorem failure (H : Horizon REC) (E : Evaluation REC) : ¬ SimpleCompact H E :=
  fun hc ↦ Model.not_wkl₀_rec ((wkl₀_iff_of_rca₀ REC).mpr ((reversal H E).mp hc))

theorem unbounded_counterexample (H : Horizon REC) (E : Evaluation REC) :
    ∃ F ∈ REC.funs, Windows H E F ∧ (∀ X ∈ REC.sets, ¬Common H E F X) ∧
      ∀ b, ∃ i, b ≤ H.h (F i) := by
  have hn := failure H E
  unfold SimpleCompact at hn
  push Not at hn
  obtain ⟨F, hf, hw, hx⟩ := hn
  refine ⟨F, hf, hw, hx, fun b ↦ ?_⟩
  by_contra! h
  obtain ⟨X, hm, hc⟩ := uniform H E hf b h hw
  exact hx X hm hc

/-- This exclusion is conditional on a sentence interpretation. It supplies no such translation. -/
theorem obstruction {σ : SecondOrder.Sentence ℒₒᵣ}
    (implies : REC.Models σ → ∀ H E, SimpleCompact (𝔐 := REC) H E) :
    ¬(Deduction.rca₀Calculus ⊢ σ) := by
  obtain ⟨H⟩ := horizon_exists REC
  obtain ⟨E⟩ := evaluation_exists REC
  exact fun h ↦ failure H E (implies (Deduction.rca₀_sound h REC) H E)

end ReverseMath.Monitor
