import Applications.QuantumSemantics.Core

/-! Finite channels with an explicit environment. The untouched register is on the right. -/

namespace QuantumSemantics
open Matrix
open scoped Kronecker ComplexOrder
noncomputable section

structure Channel (A B E : Type) [Fintype A] [DecidableEq A] [Fintype B] [Fintype E] where
  op : E → Matrix B A ℂ
  complete : ∑ e, (op e)ᴴ * op e = 1

namespace Channel
variable {A B C E F R : Type} [Fintype A] [DecidableEq A] [Fintype B]
  [Fintype C] [Fintype E] [Fintype F] [Fintype R]

def run (c : Channel A B E) (ρ : Operator A) : Operator B :=
  ∑ e, c.op e * ρ * (c.op e)ᴴ

theorem trace_run (c : Channel A B E) (ρ : Operator A) : (c.run ρ).trace = ρ.trace := by
  simp only [run, trace_sum, trace_mul_cycle (c.op _) ρ]
  rw [← trace_sum, ← Matrix.sum_mul, c.complete, Matrix.one_mul]

theorem state [DecidableEq B] (c : Channel A B E) {ρ : Operator A} (h : IsState ρ) :
    IsState (c.run ρ) :=
  ⟨posSemidef_sum _ fun _ _ => h.1.mul_mul_conjTranspose_same _, by rw [trace_run]; exact h.2⟩

def comp [DecidableEq B] (d : Channel B C F) (c : Channel A B E) : Channel A C (E × F) where
  op p := d.op p.2 * c.op p.1
  complete := by
    rw [Fintype.sum_prod_type]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [← Matrix.mul_assoc (d.op _)ᴴ, ← Matrix.mul_sum, ← Matrix.sum_mul,
      d.complete, Matrix.one_mul]
    exact c.complete

theorem run_comp [DecidableEq B] (d : Channel B C F) (c : Channel A B E) (ρ : Operator A) :
    (d.comp c).run ρ = d.run (c.run ρ) := by
  simp only [run, comp, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]
  rw [Finset.sum_comm]

def extend [DecidableEq R] (c : Channel A B E) : Channel (A × R) (B × R) E where
  op e := c.op e ⊗ₖ 1
  complete := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    rw [← one_kronecker_one, ← c.complete]
    ext
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

def block (ρ : Operator (A × R)) (i j : R) : Operator A :=
  ρ.submatrix (·, i) (·, j)

theorem block_extend [DecidableEq R] (c : Channel A B E) (ρ : Operator (A × R)) (i j : R) :
    block (c.extend.run ρ) i j = c.run (block ρ i j) := by
  ext
  simp [block, run, extend, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, conjTranspose_apply, Matrix.one_apply, apply_ite (starRingEnd ℂ)]

/-- Resolving the environment index implements partial trace. -/
def dilate (V : Matrix C A ℂ) (h : Vᴴ * V = 1) (split : B × E ≃ C) :
    Channel A B E where
  op e := V.submatrix (fun b => split (b,e)) id
  complete := by
    rw [← h]
    ext x y
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply]
    rw [← Equiv.sum_comp split (fun z => star (V z x) * V z y), Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl

def discard [DecidableEq C] (split : B × E ≃ C) : Channel C B E :=
  dilate 1 (by simp) split

omit [Fintype A] [DecidableEq A] in
theorem discard_mul [DecidableEq C] (split : B × E ≃ C) (e : E) (V : Matrix C A ℂ) :
    (discard split).op e * V = V.submatrix (fun b => split (b,e)) id := by
  ext
  simp [discard, dilate, Matrix.mul_apply, Matrix.one_apply]

theorem run_apply (c : Channel A B E) (ρ : Operator A) (x y : B) :
    c.run ρ x y = ∑ e, ∑ j, ∑ i, c.op e x i * ρ i j * star (c.op e y j) := by
  simp only [run, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]

end Channel
end
end QuantumSemantics
