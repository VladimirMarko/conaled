import Applications.QuantumSemantics.Selection
import Applications.QuantumSemantics.Copy

/-! Key erasures. A missing whole pair destroys every input dependence.
Keeping exactly one half of every pair can preserve a classical observable. -/

namespace QuantumSemantics.Encryption
open Matrix Channel Qubit
open scoped Kronecker ComplexOrder
noncomputable section

variable {n m : ℕ}

/-- Keep both halves at all labels except j, in succAbove order. -/
def skipPair (j : Fin (n+1)) : Pairs n × (Bit × Bit) ≃ Pairs (n+1) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (Equiv.prodCongr ((Equiv.prodComm _ _).trans (join j)) ((Equiv.prodComm _ _).trans (join j)))

private def coeff (v : Pairs n) (μ : Fin 4) : ℂ :=
  weight n * (phase μ / 2) * power n (pauli μ) v.1 v.2

private def factors (a : Bit) (v : Pairs n) : Matrix (Fin 4) Bit ℂ :=
  Matrix.of fun μ i => coeff v μ * pauli μ a i

private theorem factor_pair (j : Fin (n+1)) (a i : Bit) (v : Pairs n) (r : Bit × Bit) :
    (encode (n+1)).op a (skipPair j (v,r)) i = (bell * factors a v) r i := by
  change weight (n+1) * (encoder (n+1)).matrix (a,join j (r.1,v.1)) (i,join j (r.2,v.2)) = _
  rw [expansion, Matrix.sum_apply, Finset.mul_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [Matrix.smul_apply, smul_eq_mul, globalOp, kroneckerMap_apply, power_join,
    factors, of_apply, bell, coeff, weight, pow_succ]
  ring

private theorem factors_gram (v w : Pairs n) :
    ∑ a, (factors a w)ᴴ * factors a v = (∑ μ, star (coeff w μ) * coeff v μ) • (1 : Q) := by
  ext i k
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, factors, of_apply,
    star_mul, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro μ _
  have hu : (pauli μ)ᴴ * pauli μ = 1 := by
    fin_cases μ <;> ext b c <;> fin_cases b <;> fin_cases c <;>
      simp [pauli, x, z, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  rw [← hu, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [conjTranspose_apply]
  ring

private theorem skip_pair_private (j : Fin (n+1)) (ρ : Q) (v w : Pairs n) :
    (Channel.discard (skipPair j)).run ((encode (n+1)).run ρ) v w =
      (∑ μ, star (coeff w μ) * coeff v μ) * ρ.trace := by
  rw [marginal_entry]
  simp only [run, Matrix.sum_apply]
  rw [Finset.sum_comm]
  have h (a : Bit) : ∑ r, ((encode (n+1)).op a * ρ * ((encode (n+1)).op a)ᴴ)
      (skipPair j (v,r)) (skipPair j (w,r)) =
      ((factors a w)ᴴ * factors a v * ρ).trace := by
    have he : (bell * factors a w)ᴴ * (bell * factors a v) = (factors a w)ᴴ * factors a v := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc bellᴴ, bell_unitary,
        Matrix.one_mul]
    rw [← he, ← trace_mul_cycle, trace]
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, factor_pair]
  simp_rw [h]
  rw [← trace_sum, ← Matrix.sum_mul, factors_gram, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, smul_eq_mul]

theorem missing_pair (j : Fin (n+1)) {ρ σ : Q} (h : ρ.trace = σ.trace) :
    (Channel.discard (skipPair j)).run ((encode (n+1)).run ρ) =
      (Channel.discard (skipPair j)).run ((encode (n+1)).run σ) := by
  ext
  rw [skip_pair_private, skip_pair_private, h]

theorem missing_subsets (j : Fin (n+1)) (signals noise : Finset (Fin n))
    {ρ σ : Q} (h : ρ.trace = σ.trace) :
    let observe := (Channel.discard (subsetSplit signals noise)).comp (Channel.discard (skipPair j))
    observe.run ((encode (n+1)).run ρ) = observe.run ((encode (n+1)).run σ) := by
  dsimp only
  rw [run_comp, run_comp, missing_pair j h]

/-- The lost key is at l. The selected signal is l.succAbove i, ranging
over every label distinct from l. -/
def unrelatedLoss (l : Fin (n+2)) (i : Fin (n+1)) :=
  (selectSignal i).comp (Channel.discard (skipPair l))

theorem unrelated_constant (l : Fin (n+2)) (i : Fin (n+1)) {ρ σ : Q}
    (h : ρ.trace = σ.trace) :
    (unrelatedLoss l i).run ((encode (n+2)).run ρ) =
      (unrelatedLoss l i).run ((encode (n+2)).run σ) := by
  rw [unrelatedLoss, run_comp, run_comp, missing_pair l h]

/-- Keep one register per label. True means retain S, false means retain N. -/
def halves (mask : Fin m → Bool) : Channel (Pairs m) (Word m) (Word m) :=
  Channel.discard ((Equiv.prodComm _ _).trans (exchange mask))

def partner (j : Fin m) : Fin m → Bool := fun i => decide (i = j)

theorem partner_sign (j : Fin m) : ∏ i, sign (partner j i) = -1 := by
  rw [Finset.prod_eq_single j]
  · simp [partner, sign]
  · intro i _ hi
    simp [partner, sign, hi]
  · simp

/-- A single transposition changes only the XZ term in the expansion. -/
def skew (m : ℕ) := globalOp m (x * z)
def flipped (m : ℕ) := (encoder m).matrix + skew m

theorem flipped_entry (mask : Fin m → Bool) (h : ∏ i, sign (mask i) = -1)
    (a i : Bit) (s k : Word m) :
    (encode m).op a (exchange mask (s,k)) i = weight m * flipped m (a,s) (i,k) := by
  change weight m * (encoder m).matrix (a,(exchange mask (s,k)).1)
    (i,(exchange mask (s,k)).2) = _
  simp only [flipped, skew, expansion, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, globalOp, kroneckerMap_apply, exchange_power, h]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [pauli, phase]
  left; ring

private theorem global_one (m : ℕ) : globalOp m 1 = 1 := by
  rw [globalOp, power_one, one_kronecker_one]

private theorem global_x (m : ℕ) : (globalOp m x)ᴴ = globalOp m x := by
  rw [globalOp, conjTranspose_kronecker, power_adj, x_adjoint]

private theorem global_z (m : ℕ) : (globalOp m z)ᴴ = globalOp m z := by
  have hz : zᴴ = z := by ext a b; fin_cases a <;> fin_cases b <;> simp [z]
  rw [globalOp, conjTranspose_kronecker, power_adj, hz]

theorem flipped_gram (m : ℕ) :
    (flipped m)ᴴ * flipped m = 1 + (1 / 2 : ℂ) • (skew m + (skew m)ᴴ) := by
  have hx : globalOp m x * globalOp m x = 1 := by rw [global_mul, x_square, global_one]
  have hz : globalOp m z * globalOp m z = 1 := by
    have hs : z * z = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [z, Matrix.mul_apply, Fin.sum_univ_two]
    rw [global_mul, hs, global_one]
  have hg : skew m = globalOp m x * globalOp m z := (global_mul m x z).symm
  have hga : (skew m)ᴴ = globalOp m z * globalOp m x := by
    rw [hg, conjTranspose_mul, global_x, global_z]
  have hgg : (skew m)ᴴ * skew m = 1 := by
    rw [hga, hg, Matrix.mul_assoc, ← Matrix.mul_assoc (globalOp m x), hx, Matrix.one_mul, hz]
  have h1 : globalOp m x * skew m = (skew m)ᴴ * globalOp m x := by
    rw [hga, hg, ← Matrix.mul_assoc, hx, Matrix.mul_assoc, hx, Matrix.one_mul, Matrix.mul_one]
  have h2 : globalOp m z * skew m = (skew m)ᴴ * globalOp m z := by
    rw [hga, hg, Matrix.mul_assoc]
  have hu : (encoder m).matrix = (1 / 2 : ℂ) •
      (1 - Complex.I • globalOp m z - Complex.I • globalOp m x - skew m) := by
    simp only [encoder, turn, smul_mul_assoc, mul_smul_comm, smul_smul, amplitude_complex_sq]
    rw [sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, Complex.I_mul_I, hg]
    module
  rw [flipped, conjTranspose_add, add_mul, mul_add, mul_add, (encoder m).adjoint_mul, hgg, hu]
  simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_one, global_x, global_z,
    Complex.star_def, map_div₀, map_one, map_ofNat, Complex.conj_I, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, h1, h2, hgg, Matrix.one_mul, Matrix.mul_one]
  module

theorem skew_adjoint (m : ℕ) : (skew m)ᴴ = ((-1 : ℂ) ^ (m+1)) • skew m := by
  have hs : (x * z)ᴴ = -(x * z) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [x,z]
  rw [skew, globalOp, conjTranspose_kronecker, power_adj, hs]
  ext
  simp [power, kroneckerMap_apply, Finset.prod_neg, pow_succ]
  ring

def visibility (m : ℕ) : ℂ := (1 + (-1 : ℂ) ^ (m+1)) / 2

theorem halves_gram (mask : Fin m → Bool) (h : ∏ i, sign (mask i) = -1)
    (r s : Word m) (i j : Bit) :
    ∑ y, ((halves mask).comp (encode m)).op y r i *
      star (((halves mask).comp (encode m)).op y s j) =
      weight m * weight m * ((1 : Operator (Bit × Word m)) (j,s) (i,r) +
        visibility m * ((x * z) j i * power m (x * z) s r)) := by
  have hg := flipped_gram m
  rw [skew_adjoint] at hg
  have he := congrFun (congrFun hg (j,s)) (i,r)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, skew, globalOp, kroneckerMap_apply] at he
  calc
    _ = weight m * weight m * ∑ y, star (flipped m y (j,s)) * flipped m y (i,r) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      rintro ⟨a,k⟩ _
      simp only [Channel.comp, halves, discard_mul]
      change (encode m).op a (exchange mask (k,r)) i *
        star ((encode m).op a (exchange mask (k,s)) j) = _
      rw [flipped_entry _ h, flipped_entry _ h, star_mul, weight_star]
      ring
    _ = _ := by rw [he, visibility, Matrix.mul_apply]; ring

def contrast (ρ : Q) : ℂ := ρ 0 1 - ρ 1 0

theorem odd_exchange (mask : Fin m → Bool) (h : ∏ i, sign (mask i) = -1) (ρ : Q) :
    (halves mask).run ((encode m).run ρ) =
      (weight m * weight m) • (ρ.trace • (1 : Operator (Word m)) +
        (visibility m * contrast ρ) • (power m (x * z))ᵀ) := by
  rw [← run_comp]
  ext r s
  rw [run_apply, Finset.sum_comm]
  simp_rw [show ∀ x y z : ℂ, x * y * star z = x * star z * y from fun x y z => by ring]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, halves_gram mask h]
  simp [trace, contrast, Matrix.one_apply, eq_comm (a := s) (b := r), x, z]
  split <;> ring

theorem even_exchange (mask : Fin m → Bool) (h : ∏ i, sign (mask i) = 1) (ρ : Q) :
    (halves mask).run ((encode m).run ρ) =
      (weight m * weight m * ρ.trace) • (1 : Operator (Word m)) := by
  rw [← encoded_key, ← run_comp, ← run_comp]
  unfold run
  apply Finset.sum_congr rfl
  rintro ⟨a,s⟩ _
  have he : ((halves mask).comp (encode m)).op (a,s) =
      ((Channel.discard (Equiv.prodComm (Word m) (Word m))).comp (encode m)).op (a,s) := by
    simp only [Channel.comp, halves, discard_mul]
    ext k i
    exact exchange_prepared _ h a i s k
  rw [he]

theorem partner_even (hm : Even m) (j : Fin m) (ρ : Q) :
    (halves (partner j)).run ((encode m).run ρ) =
      (weight m * weight m * ρ.trace) • (1 : Operator (Word m)) := by
  rw [odd_exchange _ (partner_sign j)]
  simp [visibility, pow_succ, hm.neg_one_pow, smul_smul]

theorem partner_odd (hm : Odd m) (j : Fin m) (ρ : Q) :
    (halves (partner j)).run ((encode m).run ρ) =
      (weight m * weight m) • (ρ.trace • (1 : Operator (Word m)) +
        contrast ρ • (power m (x * z))ᵀ) := by
  rw [odd_exchange _ (partner_sign j)]
  norm_num [visibility, pow_succ, hm.neg_one_pow]

theorem halves_collision (mask : Fin m → Bool) :
    (halves mask).run ((encode m).run p0) = (halves mask).run ((encode m).run p1) := by
  rcases sign_cases mask with he | he
  · rw [even_exchange mask he, even_exchange mask he, p0_trace, p1_trace]
  · rw [odd_exchange mask he, odd_exchange mask he, p0_trace, p1_trace]
    simp [contrast, p0, p1]

/-- Even unrestricted postprocessing cannot invert an observer with this collision. -/
theorem no_inverse {T : Type} (f : Q → T) (h : f p0 = f p1) (d : T → Q) :
    ¬ ∀ ρ, IsState ρ → ρ.trace = 1 → d (f ρ) = ρ := by
  intro hinv
  have he := hinv p0 p0_state p0_trace
  rw [h, hinv p1 p1_state p1_trace] at he
  have := congrFun (congrFun he 0) 0
  simp [p0, p1] at this

theorem partner_no_inverse (j : Fin m) (d : Operator (Word m) → Q) :
    ¬ ∀ ρ, IsState ρ → ρ.trace = 1 →
      d ((halves (partner j)).run ((encode m).run ρ)) = ρ :=
  no_inverse (fun ρ => (halves (partner j)).run ((encode m).run ρ))
    (halves_collision _) d

theorem unrelated_no_inverse (l : Fin (n+2)) (i : Fin (n+1))
    (d : Operator (Bit × Word (n+1)) → Q) :
    ¬ ∀ ρ, IsState ρ → ρ.trace = 1 →
      d ((unrelatedLoss l i).run ((encode (n+2)).run ρ)) = ρ :=
  no_inverse (fun ρ => (unrelatedLoss l i).run ((encode (n+2)).run ρ))
    (unrelated_constant l i (p0_trace.trans p1_trace.symm)) d

/-- Two eigenstates of Pauli Y. -/
def yPlus : Q := !![1/2, -Complex.I/2; Complex.I/2, 1/2]
def yMinus : Q := !![1/2, Complex.I/2; -Complex.I/2, 1/2]

theorem y_states : IsState yPlus ∧ yPlus.trace = 1 ∧ IsState yMinus ∧ yMinus.trace = 1 := by
  have h : yPlusᴴ = yPlus := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [yPlus, conjTranspose_apply]
  have hs : yPlus * yPlus = yPlus := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [yPlus, Matrix.mul_apply] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  have he : yMinus = 1 - yPlus := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [yMinus, yPlus, Matrix.one_apply] <;> ring
  have hp : yPlus.trace = 1 := by norm_num [yPlus, trace]
  have hm : yMinus.trace = 1 := by norm_num [yMinus, trace]
  exact ⟨⟨(Copy.positive h hs).1, by simp [hp]⟩, hp,
    ⟨he.symm ▸ (Copy.positive h hs).2, by simp [hm]⟩, hm⟩

def parityEffect (m : ℕ) : Operator (Word m) :=
  (1/2 : ℂ) • (1 + (-Complex.I) • (power m (x * z))ᵀ)

theorem parity_projector (hm : Odd m) :
    (parityEffect m)ᴴ = parityEffect m ∧ parityEffect m * parityEffect m = parityEffect m := by
  have ha : (power m (x*z))ᴴ = -power m (x*z) := by
    have hs : (x * z)ᴴ = -(x * z) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [x,z]
    rw [power_adj, hs]
    ext
    simp [power, Finset.prod_neg, hm.neg_one_pow]
  have hu : (power m (x*z))ᴴ * power m (x*z) = 1 := power_unitary m 2
  rw [ha, neg_mul, neg_eq_iff_eq_neg] at hu
  have ht : (power m (x*z))ᵀᴴ = -(power m (x*z))ᵀ := by
    change (power m (x*z))ᴴᵀ = _
    rw [ha, transpose_neg]
  constructor
  · simp [parityEffect, conjTranspose_smul, ht]
  · unfold parityEffect
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, Matrix.one_mul, mul_add,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul_neg,
      Complex.I_mul_I, ← transpose_mul, hu, transpose_neg, transpose_one]
    module

theorem parity_effect (hm : Odd m) : IsEffect (parityEffect m) :=
  Copy.positive (parity_projector hm).1 (parity_projector hm).2

/-- The two normalized inputs are perfectly distinguishable after partner loss. -/
theorem partner_readout (hm : Odd m) (j : Fin m) :
    expectation (parityEffect m) ((halves (partner j)).run ((encode m).run yPlus)) = 1 ∧
    expectation (parityEffect m) ((halves (partner j)).run ((encode m).run yMinus)) = 0 := by
  have hp : (halves (partner j)).run ((encode m).run yPlus) =
      (2 * (weight m * weight m)) • parityEffect m := by
    rw [partner_odd hm, y_states.2.1, parityEffect]
    have hh : contrast yPlus = -Complex.I := by simp [contrast, yPlus]; ring
    rw [hh]
    module
  have hn : (halves (partner j)).run ((encode m).run yMinus) =
      (2 * (weight m * weight m)) • (1 - parityEffect m) := by
    rw [partner_odd hm, y_states.2.2.2, parityEffect]
    have hh : contrast yMinus = Complex.I := by simp [contrast, yMinus]; ring
    rw [hh]
    module
  constructor
  · rw [expectation, hp, Matrix.mul_smul, (parity_projector hm).2, ← hp,
      trace_run, trace_run, y_states.2.1]
    rfl
  · rw [expectation, hn, Matrix.mul_smul, mul_sub, Matrix.mul_one, (parity_projector hm).2,
      sub_self, smul_zero, trace_zero]
    rfl

end
end QuantumSemantics.Encryption
