import Applications.QuantumSemantics.Encryption

/-! Exact recovery from one output and the shared key. -/

namespace QuantumSemantics.Encryption
open Matrix Qubit Channel
open scoped Kronecker
noncomputable section

variable {n : ℕ}

def weight (n : ℕ) : ℂ := (amplitude : ℂ) ^ n

@[simp] theorem weight_star (n : ℕ) : star (weight n) = weight n := by
  simp [weight]

theorem normalized (n : ℕ) : (2 : ℂ) ^ n * (weight n * weight n) = 1 := by
  simp only [weight, ← mul_pow, amplitude_complex_sq]
  norm_num

abbrev Full (n : ℕ) := (Bit × Word n) × Word n

/-- The initial signal string equals the noise string in every summand of the
product of n Bell pairs. The encoder leaves that noise string untouched. -/
def prepare (n : ℕ) : Matrix (Full n) Bit ℂ :=
  Matrix.of fun y b => weight n * (encoder n).matrix y.1 (b,y.2)

theorem column (i j : Bit) (k l : Word n) :
    ∑ t, star ((encoder n).matrix t (i,k)) * (encoder n).matrix t (j,l) =
      (1 : Operator (Bit × Word n)) (i,k) (j,l) :=
  congrFun (congrFun (encoder n).adjoint_mul (i,k)) (j,l)

theorem prepare_iso (n : ℕ) : (prepare n)ᴴ * prepare n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [prepare, of_apply, conjTranspose_apply, star_mul, weight_star]
  simp_rw [show ∀ a b : ℂ, star a * weight n * (weight n * b) =
    weight n * weight n * (star a * b) from fun a b => by ring,
    ← Finset.mul_sum, column]
  by_cases h : i = j <;> simp [Matrix.one_apply, h, nsmul_eq_mul]
  rw [mul_comm, normalized]

def encode (n : ℕ) : Channel Bit (Word n × Word n) Bit :=
  dilate (prepare n) (prepare_iso n)
    ((Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm)

def selectSignal (j : Fin (n+1)) : Channel (Word (n+1) × Word (n+1))
    (Bit × Word (n+1)) (Word n) :=
  discard ((Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (join j) (Equiv.refl _)))))

def route (p : Port n) : (Bit × Word n) × Word n ≃ Full n :=
  (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr p (Equiv.refl _))))

def access (p : Port n) : Channel Bit (Bit × Word n) (Word n) :=
  dilate (prepare n) (prepare_iso n) (route p)

theorem access_signal (j : Fin (n+1)) (ρ : Q) :
    (access (signal j)).run ρ = (selectSignal j).run ((encode (n+1)).run ρ) := by
  rw [← run_comp]
  unfold run
  rw [← Equiv.sum_comp (join j)]
  apply Finset.sum_congr rfl
  rintro ⟨a,s⟩ _
  have h : (access (signal j)).op (join j (a,s)) =
      ((selectSignal j).comp (encode (n+1))).op (a,s) := by
    simp only [Channel.comp, selectSignal, discard_mul]
    ext ⟨r,k⟩ b
    simp [access, route, signal, encode, dilate]
  rw [h]

abbrev Valid (p : Port n) : Prop := (unfoldPort p)ᴴ * unfoldPort p = 1

variable {p : Port n}

def decoder (h : Valid p) : Gate (Bit × Word n) :=
  let D := (unfoldPort p)ᴴᵀ
  have hd : D * Dᴴ = 1 := by
    have he : Dᴴ = (unfoldPort p)ᵀ := by ext; simp [D, conjTranspose_apply]
    rw [he, show D = (unfoldPort p)ᴴᵀ from rfl, ← transpose_mul, mul_eq_one_comm.mp h, transpose_one]
  ⟨D, mul_eq_one_comm.mp hd, hd⟩

def decode (h : Valid p) : Channel (Bit × Word n) Bit (Word n) :=
  dilate (decoder h).matrix (decoder h).adjoint_mul (Equiv.refl _)

/-- Before discarding the key, its output index equals the environment index.
Thus the entire residual pure vector is fixed, independently of the input. -/
theorem residual (h : Valid p) (t : Word n) (b : Bit) (k : Word n) (i : Bit) :
    ((decoder h).matrix * (access p).op t) (b,k) i =
      weight n * (1 : Operator (Bit × Word n)) (b,k) (i,t) := by
  have hh : unfoldPort p * (unfoldPort p)ᴴ = 1 := mul_eq_one_comm.mp h
  have hu := congrFun (congrFun hh (i,t)) (b,k)
  rw [Matrix.mul_apply] at hu
  have symm : (1 : Operator (Bit × Word n)) (b,k) (i,t) = (1 : Operator (Bit × Word n)) (i,t) (b,k) := by
    simp [Matrix.one_apply, eq_comm]
  rw [Matrix.mul_apply, symm, ← hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change star (unfoldPort p (b,k) y) * (weight n * unfoldPort p (i,t) y) =
    weight n * (unfoldPort p (i,t) y * star (unfoldPort p (b,k) y))
  ring

theorem decode_op (h : Valid p) (t k : Word n) :
    ((decode h).comp (access p)).op (t,k) =
      if k = t then weight n • (1 : Q) else 0 := by
  ext b i
  change ((decoder h).matrix * (access p).op t) (b,k) i = _
  rw [residual]
  split <;> simp_all [Matrix.one_apply]

theorem recover (h : Valid p) (ρ : Q) : (decode h).run ((access p).run ρ) = ρ := by
  rw [← run_comp, run, Fintype.sum_prod_type]
  simp [decode_op, smul_smul, normalized,
    ← Nat.cast_smul_eq_nsmul ℂ]

theorem selected_recovery {R : Type} [Fintype R] [DecidableEq R]
    (j : Fin (n+1)) (ρ : Operator (Bit × R)) :
    (decode (signal_unitary j)).extend.run
      ((selectSignal j).extend.run ((encode (n+1)).extend.run ρ)) = ρ := by
  ext ⟨a,i⟩ ⟨b,k⟩
  change block ((decode (signal_unitary j)).extend.run
    ((selectSignal j).extend.run ((encode (n+1)).extend.run ρ))) i k a b = _
  rw [block_extend, block_extend, block_extend, ← access_signal, recover]
  rfl

/-- Tracing one side of a balanced isometry gives a constant channel if the
Gram matrix over the hidden indices is a scaled identity. -/
theorem run_eq_trace_smul_of_gram {T Y : Type} [Fintype T] [DecidableEq T] [Fintype Y]
    (c : Channel Bit T Y) (w : ℂ)
    (h : ∀ a b i j, ∑ y, c.op y a i * star (c.op y b j) =
      w * (1 : Operator (Bit × T)) (i,a) (j,b)) (ρ : Q) :
    c.run ρ = (w * ρ.trace) • (1 : Operator T) := by
  ext a b
  rw [run_apply, Finset.sum_comm]
  simp_rw [show ∀ x y z : ℂ, x * y * star z = x * star z * y from fun x y z => by ring]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h]
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab, trace, mul_add]

def key (n : ℕ) : Channel Bit (Word n) (Bit × Word n) :=
  dilate (prepare n) (prepare_iso n) (Equiv.prodComm _ _)

theorem key_private (n : ℕ) (ρ : Q) :
    (key n).run ρ = (weight n * weight n * ρ.trace) • (1 : Operator (Word n)) := by
  apply run_eq_trace_smul_of_gram
  intro a b i j
  simp only [key, dilate, submatrix_apply, prepare, Equiv.prodComm_apply, Prod.swap_prod_mk, of_apply,
    star_mul, weight_star, id_eq]
  simp_rw [show ∀ x y : ℂ, weight n * x * (star y * weight n) =
    weight n * weight n * (star y * x) from fun x y => by ring, ← Finset.mul_sum, column]
  simp [Matrix.one_apply, eq_comm]

def complement (p : Port n) : Channel Bit (Word n) (Bit × Word n) :=
  dilate (prepare n) (prepare_iso n) ((Equiv.prodComm _ _).trans (route p))

theorem complement_private (h : Valid p) (ρ : Q) :
    (complement p).run ρ = (weight n * weight n * ρ.trace) • (1 : Operator (Word n)) := by
  apply run_eq_trace_smul_of_gram
  intro a b i j
  have hh : unfoldPort p * (unfoldPort p)ᴴ = 1 := mul_eq_one_comm.mp h
  have hu := congrFun (congrFun hh (i,a)) (j,b)
  rw [Matrix.mul_apply] at hu
  rw [← hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change weight n * unfoldPort p (i,a) y * star (weight n * unfoldPort p (j,b) y) =
    weight n * weight n * (unfoldPort p (i,a) y * star (unfoldPort p (j,b) y))
  rw [star_mul, weight_star]
  ring

theorem signal_apply (j : Fin (n+1)) (r : Bit) (t : Word (n+1)) :
    signal j (r,t) = (t j, Function.update t j r) := by
  obtain ⟨⟨a,s⟩, rfl⟩ := (join j).surjective t
  simp [signal]
  constructor
  · simp [join]
  · funext i
    cases i using Fin.succAboveCases j with
    | x => simp [join]
    | p i => simp [join, Fin.succAbove_ne]

/-- Trace all but slot j in the complement of a different port l. -/
def singleSignal (j l : Fin (n+1)) (ρ : Q) : Q :=
  (Channel.discard (join j)).run ((complement (signal l)).run ρ)

theorem single_private (j l : Fin (n+1)) (ρ : Q) :
    singleSignal j l ρ = ρ.trace • mixed := by
  rw [singleSignal, complement_private (signal_unitary l)]
  have hw : (2 : ℂ)^n * (weight (n+1) * weight (n+1)) = 1/2 := by
    have hh := normalized (n+1)
    rw [pow_succ] at hh
    linear_combination hh / 2
  ext a b
  simp [run, Channel.discard, dilate, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply,
    nsmul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [mixed] <;> linear_combination ρ.trace * hw

/-- With l distinct from j the hidden swap acts solely on the traced indices. -/
theorem single_eq (j : Fin (n+2)) (i : Fin (n+1)) (ρ : Q) :
    singleSignal j (j.succAbove i) ρ =
      (Channel.discard (Equiv.refl (Bit × Word (n+2)))).run
        ((selectSignal j).run ((encode (n+2)).run ρ)) := by
  rw [singleSignal, ← access_signal, ← run_comp, ← run_comp]
  let e := (Equiv.prodAssoc Bit (Word (n+2)) (Word (n+1))).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        ((Equiv.prodCongr (signal i) (Equiv.refl _)).trans
          (Equiv.prodCongr (join j) (Equiv.refl _)))))
  unfold run
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a,k⟩,s⟩ _
  simp only [Channel.comp, discard_mul]
  have update (b : Bit) : Function.update (join j (s i, Function.update s i a)) j b =
      Function.update (join j (b,s)) (j.succAbove i) a := by
    funext m
    cases m using Fin.succAboveCases j <;> simp [join, Function.update_apply, Fin.succAbove_ne,
      Ne.symm (Fin.succAbove_ne j i)]
  congr 2 <;> ext b c <;>
    simp [e, complement, access, route, dilate, signal_apply, update,
      show ∀ (b : Bit) (v : Word (n+1)), join j (b,v) j = b by intros; simp [join],
      show ∀ b : Bit, join j (b,s) (j.succAbove i) = s i by intros; simp [join]]

theorem signal_private (j : Fin (n+2)) (ρ : Q) :
    (Channel.discard (Equiv.refl (Bit × Word (n+2)))).run
      ((selectSignal j).run ((encode (n+2)).run ρ)) = ρ.trace • mixed := by
  rw [← single_eq j 0, single_private]

theorem encoded_key (n : ℕ) (ρ : Qubit.Q) :
    (Channel.discard (Equiv.prodComm (Word n) (Word n))).run ((encode n).run ρ) =
      (weight n * weight n * ρ.trace) • (1 : Operator (Word n)) := by
  rw [← key_private, ← run_comp]
  unfold run
  apply Finset.sum_congr rfl
  rintro ⟨a,s⟩ _
  simp only [Channel.comp, discard_mul]
  rfl

end
end QuantumSemantics.Encryption
