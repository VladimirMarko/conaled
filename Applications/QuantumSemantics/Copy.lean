import Applications.QuantumSemantics.Channel

/-! Pure-state obstruction for arbitrary finite Kraus channels (#764). -/

namespace QuantumSemantics.Copy
open Matrix
open scoped ComplexOrder Kronecker
noncomputable section

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]

def projector (u : A → ℂ) : Operator A := vecMulVec u (star u)

omit [Fintype A] [DecidableEq A] in
theorem adjoint (u : A → ℂ) : (projector u)ᴴ = projector u := by
  simp [projector, conjTranspose_vecMulVec]

omit [DecidableEq A] in
theorem square {u : A → ℂ} (h : star u ⬝ᵥ u = 1) :
    projector u * projector u = projector u := by
  simp [projector, vecMulVec_mul_vecMulVec, h]

theorem positive {P : Operator A} (ha : Pᴴ = P) (hs : P * P = P) :
    P.PosSemidef ∧ (1 - P).PosSemidef := by
  constructor
  · simpa only [ha, hs] using posSemidef_conjTranspose_mul_self P
  · have he : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, ha, sub_mul, Matrix.one_mul, mul_sub,
        Matrix.mul_one, hs, sub_self, sub_zero]
    exact he ▸ posSemidef_conjTranspose_mul_self (1 - P)

def pull (c : Channel A B E) (P : Operator B) : Operator A :=
  ∑ e, (c.op e)ᴴ * P * c.op e

theorem effect (c : Channel A B E) {P : Operator B} (h : IsEffect P) :
    IsEffect (pull c P) := by
  refine ⟨posSemidef_sum _ fun _ _ => h.1.conjTranspose_mul_mul_same _, ?_⟩
  have hp : (pull c (1 - P)).PosSemidef :=
    posSemidef_sum _ fun _ _ => h.2.conjTranspose_mul_mul_same _
  simpa only [pull, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Finset.sum_sub_distrib, c.complete] using hp

omit [DecidableEq B] in
theorem evaluate (c : Channel A B E) (P : Operator B) (v : A → ℂ) :
    star v ⬝ᵥ pull c P *ᵥ v = (P * c.run (projector v)).trace := by
  have he : (pull c P * projector v).trace = star v ⬝ᵥ pull c P *ᵥ v := by
    rw [projector, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [← he]
  simp only [pull, Channel.run, Matrix.sum_mul, Matrix.mul_sum, trace_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, trace_mul_cycle (P * c.op e) (projector v) (c.op e)ᴴ]
  simp only [Matrix.mul_assoc]

omit [DecidableEq A] in
theorem overlap (u v : A → ℂ) :
    (projector u * projector v).trace = (star u ⬝ᵥ v) * (star v ⬝ᵥ u) := by
  rw [projector, projector, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_comm u]

theorem lower {P : Operator A} (h : IsEffect P) (u v : A → ℂ) (hu : star u ⬝ᵥ u = 1)
    (he : star u ⬝ᵥ P *ᵥ u = 1) :
    (star u ⬝ᵥ v) * (star v ⬝ᵥ u) ≤ star v ⬝ᵥ P *ᵥ v := by
  have fix := (h.2.dotProduct_mulVec_zero_iff (x := u)).mp
    (by simp [sub_mulVec, dotProduct_sub, hu, he])
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at fix
  have hv : star u ⬝ᵥ P *ᵥ v = star u ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← h.1.isHermitian.eq, ← star_mulVec, ← fix]
  have hp := h.1.dotProduct_mulVec_nonneg (v - (star u ⬝ᵥ v) • u)
  rw [mulVec_sub, mulVec_smul, ← fix, star_sub, star_smul, sub_dotProduct,
    smul_dotProduct, dotProduct_sub, dotProduct_sub, hv, dotProduct_smul, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_one, sub_self, mul_zero, sub_zero] at hp
  exact sub_nonneg.mp hp

/-- Any finite discarded environment is allowed. The two designated outputs
must jointly equal the product of the two desired pure states. -/
theorem no_cloning (c : Channel A (A × A) E) (u v : A → ℂ)
    (hu : star u ⬝ᵥ u = 1) (_hv : star v ⬝ᵥ v = 1)
    (hne : 0 < (star u ⬝ᵥ v) * (star v ⬝ᵥ u))
    (hd : (star u ⬝ᵥ v) * (star v ⬝ᵥ u) < 1)
    (cu : c.run (projector u) = projector u ⊗ₖ projector u)
    (cv : c.run (projector v) = projector v ⊗ₖ projector v) : False := by
  let P := projector u ⊗ₖ projector u
  have hp : IsEffect P := positive (by simp [P, conjTranspose_kronecker, adjoint])
    (by rw [show P = _ from rfl, ← mul_kronecker_mul, square hu])
  have he : star u ⬝ᵥ pull c P *ᵥ u = 1 := by
    rw [evaluate, cu]
    simp only [P, ← mul_kronecker_mul, trace_kronecker, overlap, hu, one_mul]
  have h := lower (effect c hp) u v hu he
  rw [evaluate, cv] at h
  simp only [P, ← mul_kronecker_mul, trace_kronecker, overlap] at h
  exact (not_lt_of_ge h) (mul_lt_of_lt_one_right hne hd)

/-- Coherently embed a classical label in the diagonal subspace. -/
def duplicate (A : Type) [DecidableEq A] : Matrix (A × A) A ℂ :=
  Matrix.of fun p a => if p = (a,a) then 1 else 0

theorem duplicate_iso : (duplicate A)ᴴ * duplicate A = 1 := by
  ext i j
  simp [duplicate, Matrix.mul_apply, conjTranspose_apply, apply_ite (starRingEnd ℂ),
    Matrix.one_apply, eq_comm]

theorem classical_copy (a : A) :
    duplicate A * diagonal (Pi.single a (1 : ℂ)) * (duplicate A)ᴴ =
      diagonal (Pi.single a 1) ⊗ₖ diagonal (Pi.single a 1) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [duplicate, Matrix.mul_diagonal, conjTranspose_apply, apply_ite (starRingEnd ℂ),
      diagonal_apply, kroneckerMap_apply, Pi.single_apply]
    split_ifs <;> simp_all
  · intro b _ hb
    simp [Matrix.mul_diagonal, hb]
  · simp

end
end QuantumSemantics.Copy
