import Applications.QuantumSemantics.Channel
import Applications.QuantumSemantics.Qubit

/-! The two quarter turns of Yamaguchi and Kempf (2501.02757v3, equations 2 and 6).
We use real Pauli representatives, including XZ = -iY. -/

namespace QuantumSemantics.Encryption
open Matrix Qubit
open scoped Kronecker
noncomputable section

abbrev Bit := Fin 2
abbrev Word (n : ℕ) := Fin n → Bit

def z : Q := !![1, 0; 0, -1]

def power (n : ℕ) (P : Q) : Operator (Word n) :=
  Matrix.of fun a b => ∏ i, P (a i) (b i)

variable {n : ℕ}

theorem power_mul (n : ℕ) (P T : Q) : power n P * power n T = power n (P * T) := by
  ext a b
  simp only [power, Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => P (a i) j * T j (b i))).symm

@[simp] theorem power_one (n : ℕ) : power n 1 = 1 := by
  ext a b
  by_cases h : a = b
  · subst b; simp [power, Matrix.one_apply]
  rw [Matrix.one_apply, ite_eq_right h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem power_adj (n : ℕ) (P : Q) : (power n P)ᴴ = power n Pᴴ := by
  ext
  simp [power, conjTranspose_apply]

def globalOp (n : ℕ) (P : Q) : Operator (Bit × Word n) := P ⊗ₖ power n P

theorem global_mul (n : ℕ) (P T : Q) :
    globalOp n P * globalOp n T = globalOp n (P * T) := by
  rw [globalOp, globalOp, ← mul_kronecker_mul, power_mul, globalOp]

variable {A : Type} [Fintype A] [DecidableEq A]

def turn (M : Operator A) : Operator A := (amplitude : ℂ) • (1 - Complex.I • M)

theorem turn_unitary (M : Operator A) (h : Mᴴ = M) (hs : M * M = 1) :
    (turn M)ᴴ * turn M = 1 := by
  simp only [turn, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, h,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I, smul_mul_assoc, mul_smul_comm,
    smul_smul, amplitude_complex_sq]
  rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, hs, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
  module

theorem global_turn (n : ℕ) (P : Q) (h : Pᴴ = P) (hs : P * P = 1) :
    (turn (globalOp n P))ᴴ * turn (globalOp n P) = 1 := by
  apply turn_unitary
  · rw [globalOp, conjTranspose_kronecker, power_adj, h]
  · rw [global_mul, hs, globalOp, power_one, one_kronecker_one]

theorem x_turn (n : ℕ) :
    (turn (globalOp n x))ᴴ * turn (globalOp n x) = 1 := by
  apply global_turn <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [x, Matrix.mul_apply, Fin.sum_univ_two]

theorem z_turn (n : ℕ) :
    (turn (globalOp n z))ᴴ * turn (globalOp n z) = 1 := by
  apply global_turn <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [z, Matrix.mul_apply, Fin.sum_univ_two]

def encoder (n : ℕ) : Gate (Bit × Word n) :=
  let U := turn (globalOp n x) * turn (globalOp n z)
  have h : Uᴴ * U = 1 := by
    unfold U
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (turn (globalOp n x)),
      x_turn, Matrix.one_mul, z_turn]
  ⟨U, h, mul_eq_one_comm.mp h⟩

def pauli : Fin 4 → Q := ![1, x, x * z, z]
def phase : Fin 4 → ℂ := ![1, -Complex.I, -1, -Complex.I]

theorem expansion (n : ℕ) :
    (encoder n).matrix = ∑ μ, (phase μ / 2) • globalOp n (pauli μ) := by
  simp only [encoder, turn, smul_mul_assoc, mul_smul_comm, smul_smul,
    amplitude_complex_sq, Fin.sum_univ_four, phase, pauli, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, Complex.I_mul_I, global_mul]
  have hi : globalOp n 1 = 1 := by rw [globalOp, power_one, one_kronecker_one]
  rw [hi]
  change _ = ((1 : ℂ) / 2) • (1 : Operator (Bit × Word n)) + (-Complex.I / 2) • globalOp n x +
    ((-1 : ℂ) / 2) • globalOp n (x * z) + (-Complex.I / 2) • globalOp n z
  module

theorem power_unitary (n : ℕ) (μ : Fin 4) :
    (power n (pauli μ))ᴴ * power n (pauli μ) = 1 := by
  rw [power_adj, power_mul]
  have h : (pauli μ)ᴴ * pauli μ = 1 := by
    fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, x, z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  rw [h, power_one]

def bell : Matrix (Bit × Bit) (Fin 4) ℂ :=
  Matrix.of fun p μ => (amplitude : ℂ) * pauli μ p.1 p.2

theorem bell_unitary : bellᴴ * bell = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bell, pauli, x, z, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      conjTranspose_apply, amplitude_complex_sq, Matrix.one_apply] <;> norm_num

/-- A selected signal and its key bit control a unitary on the remaining bits. -/
def controlled (n : ℕ) : Operator (Fin 4 × Word n) :=
  Matrix.of fun p q => if p.1 = q.1 then
    phase p.1 * power n (pauli p.1) p.2 q.2 else 0

theorem controlled_unitary (n : ℕ) : (controlled n)ᴴ * controlled n = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [controlled, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    of_apply, apply_ite star, star_zero, ite_mul, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  by_cases h : i = j
  · subst j
    have hp : star (phase i) * phase i = 1 := by
      fin_cases i <;> simp [phase, Complex.I_mul_I]
    have hu := congrFun (congrFun (power_unitary n i) a) b
    simp only [Matrix.mul_apply, conjTranspose_apply] at hu
    simp only [↓reduceIte, star_mul]
    simp_rw [show ∀ u v : ℂ, star u * star (phase i) * (phase i * v) = star u * v from
      fun u v => by rw [mul_assoc, ← mul_assoc (star (phase i)), hp, one_mul]]
    simpa [Matrix.one_apply] using hu
  · simp [h]

def bellGate (n : ℕ) : Operator ((Bit × Bit) × Word n) :=
  (bell ⊗ₖ 1) * controlled n * (bell ⊗ₖ (1 : Operator (Word n)))ᴴ

theorem bellGate_unitary (n : ℕ) : (bellGate n)ᴴ * bellGate n = 1 := by
  let B := bell ⊗ₖ (1 : Operator (Word n))
  have h : Bᴴ * B = 1 := by
    unfold B
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, bell_unitary, conjTranspose_one,
      Matrix.one_mul, one_kronecker_one]
  have h' : B * Bᴴ = 1 :=
    (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp [Bit]))).mp h
  change (B * controlled n * Bᴴ)ᴴ * (B * controlled n * Bᴴ) = 1
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (Bᴴ), Matrix.mul_assoc _ Bᴴ, ← Matrix.mul_assoc Bᴴ, h,
    Matrix.one_mul, controlled_unitary, Matrix.one_mul, h']

def join (j : Fin (n+1)) : Bit × Word n ≃ Word (n+1) :=
  Fin.insertNthEquiv (fun _ => Bit) j

theorem power_join (j : Fin (n+1)) (P : Q) (a b : Bit) (s k : Word n) :
    power (n+1) P (join j (a,s)) (join j (b,k)) = P a b * power n P s k := by
  simp only [power, of_apply]
  rw [Fin.prod_univ_succAbove _ j]
  simp [join]

theorem pauli_real (μ : Fin 4) (a b : Bit) : star (pauli μ a b) = pauli μ a b := by
  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    simp [pauli, x, z]

theorem reshuffle (j : Fin (n+1)) (a b r u : Bit) (s k : Word n) :
    (encoder (n+1)).matrix (a, join j (r,s)) (b, join j (u,k)) =
      bellGate n ((a,b),s) ((r,u),k) := by
  rw [expansion]
  simp only [bellGate, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, controlled, of_apply, conjTranspose_apply, apply_ite star,
    star_zero, mul_ite, ite_mul, mul_zero, zero_mul, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.ite_sum_zero,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, globalOp, power_join]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [bell, of_apply, star_mul, pauli_real, Complex.star_def, Complex.conj_ofReal]
  ring_nf
  rw [sq, amplitude_complex_sq]

abbrev Port (n : ℕ) := Equiv.Perm (Bit × Word n)

/-- Move the chosen signal to the output position, leaving the old A in its slot. -/
def signal (j : Fin (n+1)) : Port (n+1) :=
  let e := Equiv.prodCongr (Equiv.refl Bit) (join j).symm
  let a := Equiv.prodAssoc Bit Bit (Word n)
  e.trans (a.symm.trans ((Equiv.prodCongr (Equiv.prodComm Bit Bit) (Equiv.refl (Word n))).trans
    (a.trans e.symm)))

def unfoldPort (p : Port n) : Operator (Bit × Word n) :=
  Matrix.of fun b r => (encoder n).matrix (p (r.1,b.2)) (b.1,r.2)

theorem signal_unitary (j : Fin (n+1)) :
    (unfoldPort (signal j))ᴴ * unfoldPort (signal j) = 1 := by
  let e := (Equiv.prodCongr (Equiv.refl Bit) (join j).symm).trans
    (Equiv.prodAssoc Bit Bit (Word n)).symm
  let f := e.trans (Equiv.prodCongr (Equiv.prodComm Bit Bit) (Equiv.refl (Word n)))
  have he : unfoldPort (signal j) = (bellGate n).submatrix f e := by
    ext ⟨b,t⟩ ⟨r,k⟩
    obtain ⟨⟨a,s⟩, rfl⟩ := (join j).surjective t
    obtain ⟨⟨u,k⟩, rfl⟩ := (join j).surjective k
    simpa [unfoldPort, signal, e, f] using reshuffle j a b r u s k
  rw [he, conjTranspose_submatrix, submatrix_mul_equiv, bellGate_unitary, submatrix_one_equiv]

theorem power_symm (hn : Even n) (μ : Fin 4) (s k : Word n) :
    power n (pauli μ) s k = power n (pauli μ) k s := by
  have hs : ∀ a b, pauli μ a b =
      (if μ = 2 then (-1 : ℂ) else 1) * pauli μ b a := by
    intro a b
    fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [pauli, x, z]
  simp only [power, of_apply]
  calc
    _ = ∏ i, (if μ = 2 then (-1 : ℂ) else 1) * pauli μ (k i) (s i) :=
      Finset.prod_congr rfl fun _ _ => hs _ _
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      split <;> simp [hn.neg_one_pow]

theorem original_unitary (hn : Even n) :
    (unfoldPort (Equiv.refl (Bit × Word n)))ᴴ * unfoldPort (Equiv.refl (Bit × Word n)) = 1 := by
  have he : unfoldPort (Equiv.refl (Bit × Word n)) = (encoder n).matrixᵀ := by
    ext ⟨b,t⟩ ⟨r,k⟩
    simp only [unfoldPort, of_apply, Equiv.refl_apply, transpose_apply, expansion,
      Matrix.sum_apply, Matrix.smul_apply, globalOp, kroneckerMap_apply]
    simp_rw [power_symm hn _ t k]
  rw [he]
  change (encoder n).matrixᴴᵀ * (encoder n).matrixᵀ = 1
  rw [← Matrix.transpose_mul, (encoder n).mul_adjoint, transpose_one]

end
end QuantumSemantics.Encryption
