import RichQueries

/-! Closed bounded-until principles in the original restricted calculus. -/
namespace ReverseMath.Monitor.Rich.Logic
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
open Sentences Restricted
variable {m n : ℕ} {𝔐 : Model} [RCA₀ 𝔐]

def compact : Form 0 0 :=
  onTables (allFun (Sentences.windows 🡒 (∃² Sentences.common)))

def fixed : Form 0 0 :=
  onTables (allFun (∀¹ (Sentences.bound 🡒 Sentences.windows 🡒 (∃² Sentences.common))))

theorem compact_iff (𝔐 : Model) [RCA₀ 𝔐] :
    𝔐.Models compact ↔
      ∀ (H : Horizon 𝔐) (E : Evaluation 𝔐) (W : Width H) (D : Direct E), Compact W D := by
  simp only [compact, onTables_iff, functions, imp, finite_iff, some_set, shared_iff, Compact]

theorem fixed_iff (𝔐 : Model) [RCA₀ 𝔐] :
    𝔐.Models fixed ↔
      ∀ (H : Horizon 𝔐) (E : Evaluation 𝔐) (W : Width H) (D : Direct E),
        ∀ F ∈ 𝔐.funs, ∀ b, (∀ i, W.h (F i) < b) → Finite W D F → ∃ X ∈ 𝔐.sets, Shared W D F X := by
  simp only [fixed, onTables_iff, functions, all, imp, bounded_iff, finite_iff, some_set, shared_iff]

theorem fixed_valid (𝔐 : Model) [RCA₀ 𝔐] : 𝔐.Models fixed :=
  (fixed_iff 𝔐).mpr fun _ _ W D _ hf => bounded W D hf

theorem expansion (𝔐 : Model) [RCA₀ 𝔐] :
    𝔐.Models compact ↔ 𝔐.Models Sentences.compact := by
  rw [compact_iff, Sentences.compact_iff]
  constructor
  · intro h H E
    obtain ⟨W⟩ := width_exists H
    obtain ⟨D⟩ := direct_exists E
    exact (Rich.compact_iff W D).mp (h H E W D)
  · exact fun h H E W D => (Rich.compact_iff W D).mpr (h H E)

theorem comparison (𝔐 : Model) [RCA₀ 𝔐] : 𝔐.Models compact ↔ WKL 𝔐 :=
  (expansion 𝔐).trans (Sentences.comparison 𝔐)

theorem portable_compact : Portable compact :=
  portable_onTables <| Portable.function <|
    Portable.imp Portable.windows (Portable.some_set Portable.common)

theorem portable_fixed : Portable fixed :=
  portable_onTables <| Portable.function <| Portable.all <| Portable.imp Portable.bound <|
    Portable.imp Portable.windows (Portable.some_set Portable.common)

theorem provision : Deduction.rca₀Calculus ⊢ available :=
  (exact_logic portable_available).mpr available_valid

theorem agreement : Deduction.rca₀Calculus ⊢ (compact 🡘 Sentences.compact) := by
  apply (exact_logic (Portable.equiv portable_compact Portable.compact)).mpr
  intro B _
  rw [closed, equiv, ← closed, ← closed]
  exact expansion B

theorem reversal : Deduction.rca₀Calculus ⊢ (compact 🡘 weak) := by
  apply (exact_logic (Portable.equiv portable_compact Portable.weak)).mpr
  intro B _
  rw [closed, equiv, ← closed, ← closed, comparison, weak_iff]

theorem uniform : Deduction.rca₀Calculus ⊢ fixed :=
  (exact_logic portable_fixed).mpr fixed_valid

/-- The failure occurs even with actual tables and every finite test passing. -/
theorem computable : Model.REC.Models available ∧ ¬Model.REC.Models compact := by
  obtain ⟨H⟩ := horizon_exists Model.REC
  obtain ⟨E⟩ := evaluation_exists Model.REC
  obtain ⟨W⟩ := width_exists H
  obtain ⟨D⟩ := direct_exists E
  obtain ⟨F, hf, hw, hx, _⟩ := counterexample W D
  refine ⟨available_valid _, fun h => ?_⟩
  obtain ⟨X, hm, hs⟩ := (compact_iff _).mp h H E W D F hf hw
  exact hx X hm hs

theorem unprovable : ¬(Deduction.rca₀Calculus ⊢ compact) :=
  fun h => computable.2 (Deduction.rca₀_sound h Model.REC)

end ReverseMath.Monitor.Rich.Logic
