import Applications.Matroid.CodeResiduals
import Applications.Matroid.TrellisEdges

/-! # A minimal complete deterministic recognizer for a linear block code -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker.CodeLanguage
open LanguageDerivatives SyndromeDecoder CodeTrellis
open scoped Classical
variable {E : Type} {n : ℕ} (e : Fin n ≃ E) (C : Submodule Bit (E → Bit))

def machine : Machine Bit (States e C) where
  nullable s := decide ([] ∈ s.val)
  next s a := ⟨residual a s.val,by
    obtain ⟨u,hu⟩ := s.property
    refine ⟨u ++ [a],?_⟩
    rw [← hu,after,after,residualWord_append]
    rfl⟩

def start : States e C := ⟨after e C [],[],rfl⟩

theorem correct : (machine e C).Correct Subtype.val where
  nullable _ := decide_eq_true_iff
  next _ _ := rfl

theorem recognizes (w : List Bit) :
    (machine e C).run (start e C) w = true ↔ w ∈ language e C :=
  Machine.run_correct (correct e C) _ _

theorem finite_layer [Finite E] (i : Fin (n+1)) : Finite (Layer e C i) :=
  Finite.of_surjective _ (codeState_surjective C _)

theorem finite_states [Finite E] : Finite (States e C) := by
  have := finite_layer e C
  rw [← classify_range]
  exact Set.finite_range _

/-- All terminal prefixes that are words have residual {ε}. The one empty
residual is reachable even for the full code, by reading an extra bit. -/
theorem state_count [Fintype E] : Nat.card (States e C) = vertices e C + 1 := by
  have := finite_layer e C
  rw [← classify_range,← Nat.card_congr (Equiv.ofInjective _ (classify_injective e C))]
  let := Fintype.ofFinite (Σ i, Layer e C i)
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,Nat.card_sigma]
  rfl

variable {A : Type} (m : Machine Bit A) (a : A)

private theorem run_append (u w : List Bit) :
    m.run (u.foldl m.next a) w = m.run a (u ++ w) := by
  induction u generalizing a with
  | nil => rfl
  | cons x u ih => exact ih _

/-- A rival recognizer need not supply a meaning map or a reachability proof. -/
theorem minimal [Finite A] (h : ∀ w, m.run a w = true ↔ w ∈ language e C) :
    Nat.card (States e C) ≤ Nat.card A := by
  choose u hu using fun s : States e C => s.property
  apply Nat.card_le_card_of_injective (fun s => (u s).foldl m.next a)
  intro s t he
  apply Subtype.ext
  rw [← hu,← hu]
  apply Language.ext
  intro w
  change u s ++ w ∈ language e C ↔ u t ++ w ∈ language e C
  dsimp only at he
  rw [← h,← h,← run_append,← run_append,he]

end Applications.Matroid.FieldPlucker.CodeLanguage
