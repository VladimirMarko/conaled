import Applications.QuantumSemantics.Recovery

/-! Labelled observations of the signal/noise pairs after discarding A. -/

namespace QuantumSemantics.Encryption
open Matrix Channel Qubit
noncomputable section

abbrev Pairs (m : ℕ) := Word m × Word m

variable {m n : ℕ} {A B C D E R : Type}
  [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R]

omit [DecidableEq B] in
theorem marginal_entry (s : B × E ≃ A) (ρ : Operator A) (x y : B) :
    (Channel.discard s).run ρ x y = ∑ e, ρ (s (x,e)) (s (y,e)) := by
  simp [run, Channel.discard, dilate, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

/-- Split the discarded labels into extras retained by a larger observer and
the labels still hidden. The equivalence orders the extras after B. -/
def enlarge (s : B × E ≃ A) (f : C × D ≃ E) : (B × C) × D ≃ A :=
  (Equiv.prodAssoc _ _ _).trans ((Equiv.prodCongr (Equiv.refl _) f).trans s)

theorem trace_extras [DecidableEq C] (s : B × E ≃ A) (f : C × D ≃ E) (ρ : Operator A) :
    (Channel.discard (Equiv.refl (B × C))).run ((Channel.discard (enlarge s f)).run ρ) =
      (Channel.discard s).run ρ := by
  ext x y
  rw [marginal_entry, marginal_entry, ← Equiv.sum_comp f, Fintype.sum_prod_type]
  simp_rw [marginal_entry]
  rfl

/-- A true entry exchanges Sᵢ and Nᵢ. -/
def exchange (mask : Fin m → Bool) : Equiv.Perm (Pairs m) :=
  let f : Pairs m → Pairs m := fun p =>
    (fun i => if mask i then p.2 i else p.1 i, fun i => if mask i then p.1 i else p.2 i)
  have h : Function.Involutive f := by
    intro p
    ext i <;> simp [f] <;> split <;> simp_all
  ⟨f, f, h, h⟩

def sign (b : Bool) : ℂ := if b then -1 else 1

theorem sign_cases (pick : Fin n → Bool) :
    (∏ i, sign (pick i)) = 1 ∨ (∏ i, sign (pick i)) = -1 := by
  have h : (∏ i, sign (pick i)) * (∏ i, sign (pick i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by cases pick i <;> simp [sign]
  exact mul_self_eq_one_iff.mp h

theorem exchange_power (mask : Fin m → Bool) (μ : Fin 4) (s k : Word m) :
    power m (pauli μ) (exchange mask (s,k)).1 (exchange mask (s,k)).2 =
      (if μ = 2 then ∏ i, sign (mask i) else 1) * power m (pauli μ) s k := by
  have ht (a b : Bit) : pauli μ b a = (if μ = 2 then (-1 : ℂ) else 1) * pauli μ a b := by
    fin_cases μ <;> fin_cases a <;> fin_cases b <;> simp [pauli, x, z]
  have he : (if μ = 2 then ∏ i, sign (mask i) else 1) =
      ∏ i, if μ = 2 then sign (mask i) else 1 := by split <;> simp_all
  rw [he]
  simp only [power, of_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases h : mask i <;> simp [exchange, h, sign]
  simpa using ht (s i) (k i)

theorem exchange_prepared (mask : Fin m → Bool) (h : ∏ i, sign (mask i) = 1)
    (a b : Bit) (s k : Word m) :
    (encode m).op a (exchange mask (s,k)) b = (encode m).op a (s,k) b := by
  change weight m * (encoder m).matrix (a,(exchange mask (s,k)).1) (b,(exchange mask (s,k)).2) =
    weight m * (encoder m).matrix (a,s) (b,k)
  simp only [expansion, Matrix.sum_apply, Matrix.smul_apply, globalOp,
    kroneckerMap_apply, exchange_power, h, ite_self, one_mul]

/-- Other positions in succAbove order. Swap the complete pair as well
when needed to cancel the total sign of the skew Pauli representative. -/
def balanced (j : Fin (n+1)) (pick : Fin n → Bool) : Fin (n+1) → Bool :=
  j.insertNth (α := fun _ => Bool) (decide ((∏ i, sign (pick i)) ≠ 1)) pick

theorem balanced_sign (j : Fin (n+1)) (pick : Fin n → Bool) :
    ∏ i, sign (balanced j pick i) = 1 := by
  rw [Fin.prod_univ_succAbove _ j]
  simp only [balanced, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rcases sign_cases pick with he | he <;> rw [he] <;> norm_num [sign]

/-- Keep the complete j pair and the chosen half of every other pair.
At succAbove i, true places S in the key slot, false places N there. -/
def selection (j : Fin (n+1)) (pick : Fin n → Bool) :
    (Bit × Word (n+1)) × Word n ≃ Pairs (n+1) :=
  let s := (Equiv.prodAssoc _ _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr (join j) (Equiv.refl _))))
  s.trans (exchange (balanced j pick))

/-- At each other label, the selected register comes from the retained
word k, and its partner from the discarded word w. -/
theorem selection_labels (j : Fin (n+1)) (pick : Fin n → Bool) (b : Bit)
    (k : Word (n+1)) (w : Word n) (i : Fin n) :
    let p := selection j pick ((b,k),w)
    (p.1 (j.succAbove i), p.2 (j.succAbove i)) =
      if pick i then (k (j.succAbove i), w i) else (w i, k (j.succAbove i)) := by
  cases h : pick i <;> simp [selection, exchange, balanced, join, h]

theorem selection_run (j : Fin (n+1)) (pick : Fin n → Bool) (ρ : Q) :
    (Channel.discard (selection j pick)).run ((encode (n+1)).run ρ) =
      (selectSignal j).run ((encode (n+1)).run ρ) := by
  rw [← run_comp, ← run_comp]
  unfold run
  apply Finset.sum_congr rfl
  rintro ⟨a,s⟩ _
  have he : ((Channel.discard (selection j pick)).comp (encode (n+1))).op (a,s) =
      ((selectSignal j).comp (encode (n+1))).op (a,s) := by
    simp only [Channel.comp, selectSignal, discard_mul]
    ext ⟨b,k⟩ i
    exact exchange_prepared _ (balanced_sign j pick) a i (join j (b,s)) k
  rw [he]

theorem mixed_recovery (j : Fin (n+1)) (pick : Fin n → Bool) (ρ : Operator (Bit × R)) :
    (decode (signal_unitary j)).extend.run
      ((Channel.discard (selection j pick)).extend.run ((encode (n+1)).extend.run ρ)) = ρ := by
  ext ⟨a,i⟩ ⟨b,k⟩
  have he := block_extend (decode (signal_unitary j))
    ((Channel.discard (selection j pick)).extend.run ((encode (n+1)).extend.run ρ)) i k
  rw [block_extend (Channel.discard _), block_extend (encode _), selection_run,
    ← access_signal, recover] at he
  exact congrFun (congrFun he a) b

/-- Any subset of the remaining labelled halves can be added. -/
def extras (t : Finset (Fin n)) :
    ({i // i ∈ t} → Bit) × ({i // i ∉ t} → Bit) ≃ Word n :=
  (Equiv.piEquivPiSubtypeProd (· ∈ t) (fun _ => Bit)).symm

/-- An arbitrary labelled observer. Each word is indexed by the subtype
of its retained labels, with signals first. The two complements are hidden. -/
def subsetSplit (signals noise : Finset (Fin n)) :
    (({i // i ∈ signals} → Bit) × ({i // i ∈ noise} → Bit)) ×
    (({i // i ∉ signals} → Bit) × ({i // i ∉ noise} → Bit)) ≃ Pairs n :=
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr (extras signals) (extras noise))

theorem superset_recovery (j : Fin (n+1)) (pick : Fin n → Bool)
    (t : Finset (Fin n)) (ρ : Operator (Bit × R)) :
    (decode (signal_unitary j)).extend.run
      ((Channel.discard (Equiv.refl _)).extend.run
        ((Channel.discard (enlarge (selection j pick) (extras t))).extend.run
          ((encode (n+1)).extend.run ρ))) = ρ := by
  ext ⟨a,i⟩ ⟨b,k⟩
  have he := block_extend (decode (signal_unitary j))
    ((Channel.discard (Equiv.refl _)).extend.run
      ((Channel.discard (enlarge (selection j pick) (extras t))).extend.run
        ((encode (n+1)).extend.run ρ))) i k
  rw [block_extend (Channel.discard (Equiv.refl _)), block_extend (Channel.discard (enlarge _ _)),
    block_extend (encode _), trace_extras, selection_run, ← access_signal, recover] at he
  exact congrFun (congrFun he a) b

end
end QuantumSemantics.Encryption
