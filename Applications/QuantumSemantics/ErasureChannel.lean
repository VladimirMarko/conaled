import Applications.QuantumSemantics.Erasure
import Applications.QuantumSemantics.MeasurePrepare

/-! Measure-and-prepare decompositions of the one-key erasure channels. -/

namespace QuantumSemantics.Encryption
open Matrix Qubit Channel
open scoped ComplexOrder Kronecker
noncomputable section

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] {m n : ℕ}

/-- A trace-only channel can always prepare its response to |0⟩. -/
def constantPreparation (c : Channel Bit B E) : Preparation Bit B Unit where
  effect _ := 1
  positive _ := PosSemidef.one
  complete := by simp
  out _ := c.run p0
  valid _ := (c.state p0_state).1
  unit _ := (trace_run _ _).trans p0_trace

theorem constant_apply (c : Channel Bit B E)
    (h : ∀ ρ σ : Q, ρ.trace = σ.trace → c.run ρ = c.run σ) (ρ : Q) :
    c.run ρ = (constantPreparation c).apply ρ := by
  rw [h ρ (ρ.trace • p0) (by simp)]
  simp [constantPreparation, Preparation.apply, run, Finset.smul_sum]

def withoutOther (l : Fin (n+2)) (i : Fin (n+1)) :=
  (unrelatedLoss l i).comp (encode (n+2))

def withoutPartner (j : Fin m) := (halves (partner j)).comp (encode m)

theorem unrelated_factor (l : Fin (n+2)) (i : Fin (n+1)) :
    MeasurePrepare (withoutOther l i) := by
  refine ⟨Unit,inferInstance,constantPreparation _,constant_apply _ ?_⟩
  intro ρ σ h
  rw [withoutOther, run_comp, run_comp, unrelated_constant l i h]

theorem even_factor (hm : Even m) (j : Fin m) : MeasurePrepare (withoutPartner j) := by
  refine ⟨Unit,inferInstance,constantPreparation _,constant_apply _ ?_⟩
  intro ρ σ h
  rw [withoutPartner, run_comp, run_comp, partner_even hm, partner_even hm, h]

def yPreparation (j : Fin m) : Preparation Bit (Word m) Bool where
  effect i := if i then yPlus else yMinus
  positive i := by cases i; exact y_states.2.2.1.1; exact y_states.1.1
  complete := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [yPlus,yMinus, Matrix.sum_apply] <;> ring
  out i := (withoutPartner j).run (if i then yPlus else yMinus)
  valid i := by
    apply (Channel.state _ _).1
    cases i; exact y_states.2.2.1; exact y_states.1
  unit i := by rw [trace_run]; cases i; exact y_states.2.2.2; exact y_states.2.1

private theorem y_weights (ρ : Q) :
    (yPlus * ρ).trace + (yMinus * ρ).trace = ρ.trace ∧
    (yPlus * ρ).trace * contrast yPlus + (yMinus * ρ).trace * contrast yMinus = contrast ρ := by
  simp [trace, contrast, yPlus, yMinus, vecMul, dotProduct]
  constructor <;> ring_nf
  norm_num [Complex.I_sq]

theorem odd_apply (hm : Odd m) (j : Fin m) (ρ : Q) :
    (withoutPartner j).run ρ = (yPreparation j).apply ρ := by
  simp only [yPreparation, Preparation.apply, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, withoutPartner,
    run_comp, partner_odd hm, y_states.2.1, y_states.2.2.2]
  have h := y_weights ρ
  rw [← h.1, ← h.2]
  module

theorem partner_factor (j : Fin m) : MeasurePrepare (withoutPartner j) := by
  rcases Nat.even_or_odd m with he | ho
  · exact even_factor he j
  · exact ⟨Bool,inferInstance,yPreparation j,odd_apply ho j⟩

theorem y_reference {R : Type} [Fintype R] [DecidableEq R]
    (hm : Odd m) (j : Fin m) (ρ : Operator (Bit × R)) :
    (withoutPartner j).extend.run ρ =
      ∑ i, (yPreparation j).out i ⊗ₖ conditional ((yPreparation j).effect i) ρ :=
  reference_formula _ _ (odd_apply hm j) _

theorem read_prepared (hm : Odd m) (j : Fin m) :
    expectation (parityEffect m) ((yPreparation j).out true) = 1 ∧
    expectation (parityEffect m) ((yPreparation j).out false) = 0 := by
  simp only [yPreparation, withoutPartner, run_comp, ↓reduceIte]
  exact partner_readout hm j

end
end QuantumSemantics.Encryption
