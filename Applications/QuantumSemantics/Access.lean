import Applications.QuantumSemantics.Registers

/-! The access structure of encrypted cloning after discarding A. -/

namespace QuantumSemantics.Encryption
open Matrix Channel Qubit
noncomputable section

variable {m n : ℕ} {s t : Labels m}

def observe (s t : Labels m) :=
  (Channel.discard (subsetSplit s t)).comp (encode m)

def Covers (s t : Labels m) : Prop := ∀ i, i ∈ s ∨ i ∈ t
def CompletePair (s t : Labels m) : Prop := ∃ i, i ∈ s ∧ i ∈ t

def Recoverable (s t : Labels m) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (d : Channel (Kept s t) Bit E),
    ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Operator (Bit × R)),
      d.extend.run ((observe s t).extend.run ρ) = ρ

def Private (s t : Labels m) : Prop :=
  ∀ ρ σ : Q, IsState ρ → IsState σ → ρ.trace = 1 → σ.trace = 1 →
    (observe s t).run ρ = (observe s t).run σ

def Collision (s t : Labels m) : Prop := (observe s t).run p0 = (observe s t).run p1

theorem lift_inverse {A B E F R : Type} [Fintype A] [Fintype B] [Fintype E] [Fintype F]
    [DecidableEq A] [DecidableEq B] [Fintype R] [DecidableEq R]
    (c : Channel A B E) (d : Channel B A F) (h : ∀ ρ, d.run (c.run ρ) = ρ)
    (ρ : Operator (A × R)) : d.extend.run (c.extend.run ρ) = ρ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have he := block_extend d (c.extend.run ρ) i j
  rw [block_extend c, h] at he
  exact congrFun (congrFun he a) b

theorem full_recovery {S N : Labels (n+1)} (hc : Covers S N) (hp : CompletePair S N) :
    Recoverable S N := by
  obtain ⟨j,hj,hk⟩ := hp
  obtain ⟨u,hu⟩ := (full_wiring S N j hj hk hc).marginal
  let f := extras (rest S j ∩ rest N j)
  let cut := Channel.discard u
  let d := (decode (signal_unitary j)).comp cut
  refine ⟨_, inferInstance, d, fun R _ _ => lift_inverse _ _ ?_⟩
  intro ρ
  unfold d observe
  rw [run_comp, run_comp]
  have he := hu ((encode (n+1)).run ρ)
  have hs := trace_extras (selection j (mask (rest S j))) f ((encode (n+1)).run ρ)
  rw [selection_run, ← access_signal] at hs
  refine Eq.trans ?_ (recover (signal_unitary j) ρ)
  congr 1
  erw [← hs, ← he]
  ext
  simp only [cut, marginal_entry, Equiv.refl_apply, submatrix_apply]

theorem collision_excludes (h : Collision s t) : ¬ Recoverable s t := by
  rintro ⟨E,inst,d,hd⟩
  apply no_inverse (observe s t).run h d.run
  intro ρ _ _
  let σ : Operator (Bit × Unit) := ρ.submatrix Prod.fst Prod.fst
  have he := congrArg (fun x => block x () ()) (hd Unit σ)
  rw [block_extend, block_extend] at he
  exact he

theorem Private.collision (h : Private s t) : Collision s t :=
  h _ _ p0_state p1_state p0_trace p1_trace

theorem missing_private {S N : Labels (n+1)} (h : ¬ Covers S N) : Private S N := by
  unfold Covers at h
  push Not at h
  obtain ⟨j,hs,ht⟩ := h
  obtain ⟨u,hu⟩ := (omitted_wiring S N j hs ht).marginal
  intro ρ σ _ _ hr hs
  rw [observe, run_comp, run_comp]
  have he := missing_subsets j (rest S j) (rest N j) (hr.trans hs.symm)
  dsimp only at he
  rw [run_comp, run_comp, ← omitted_run, ← omitted_run, ← hu, ← hu] at he
  exact Matrix.submatrix_injective u.surjective u.surjective he

theorem halves_order (hc : Covers s t) (hp : ¬ CompletePair s t) :
    ∃ u : Word m ≃ Kept s t, ∀ ρ : Q,
      ((observe s t).run ρ).submatrix u u = (halves (mask s)).run ((encode m).run ρ) := by
  have ha : ∀ i, i ∈ t ↔ i ∉ s := fun i =>
    ⟨fun ht hs => hp ⟨i,hs,ht⟩, fun hs => (hc i).resolve_left hs⟩
  obtain ⟨u,hu⟩ := (half_wiring ha).marginal
  refine ⟨u, fun ρ => ?_⟩
  rw [observe, run_comp]
  exact hu _

theorem halves_private (hc : Covers s t) (hp : ¬ CompletePair s t)
    (h : ¬ (Odd m ∧ Odd s.card)) : Private s t := by
  obtain ⟨u,hu⟩ := halves_order hc hp
  intro ρ σ _ _ hr hs
  apply Matrix.submatrix_injective u.surjective u.surjective
  dsimp only
  rw [hu, hu]
  rcases Nat.even_or_odd s.card with he | ho
  · have hw := (mask_sign s).trans he.neg_one_pow
    rw [even_exchange _ hw, even_exchange _ hw, hr, hs]
  · have hm := Nat.not_odd_iff_even.mp (fun hm => h ⟨hm,ho⟩)
    have hw := (mask_sign s).trans ho.neg_one_pow
    rw [odd_exchange _ hw, odd_exchange _ hw, hr, hs]
    simp [visibility, pow_succ, hm.neg_one_pow]

/-- The Pauli-Y expectation, in complex trace convention. -/
def yStatistic (ρ : Q) := Complex.I * contrast ρ

theorem yStatistic_eq (ρ : Q) :
    yStatistic ρ = ((Complex.I • (x * z)) * ρ).trace := by
  simp [yStatistic, contrast, trace, vecMul, dotProduct, x, z]
  ring

def ClassicalOnly (s t : Labels m) : Prop :=
  Collision s t ∧
  (∀ ρ σ : Q, ρ.trace = 1 → σ.trace = 1 →
    ((observe s t).run ρ = (observe s t).run σ ↔ yStatistic ρ = yStatistic σ)) ∧
  ∃ u : Word m ≃ Kept s t, IsEffect (parityEffect m) ∧
    expectation (parityEffect m) (((observe s t).run yPlus).submatrix u u) = 1 ∧
    expectation (parityEffect m) (((observe s t).run yMinus).submatrix u u) = 0

theorem halves_classical (hc : Covers s t) (hp : ¬ CompletePair s t)
    (hm : Odd m) (hs : Odd s.card) : ClassicalOnly s t := by
  obtain ⟨u,hu⟩ := halves_order hc hp
  have hw := (mask_sign s).trans hs.neg_one_pow
  refine ⟨?_, ?_, u, parity_effect hm, ?_⟩
  · apply Matrix.submatrix_injective u.surjective u.surjective
    dsimp only
    rw [hu, hu, halves_collision]
  · intro ρ σ hr ht
    rw [← (Matrix.submatrix_injective u.surjective u.surjective).eq_iff,
      hu, hu, odd_exchange _ hw, odd_exchange _ hw, hr, ht]
    have hv : visibility m = 1 := by norm_num [visibility, pow_succ, hm.neg_one_pow]
    have hn : weight m * weight m ≠ 0 := by
      intro h
      have := normalized m
      simp [h] at this
    simp only [hv, one_mul, yStatistic, mul_right_inj' Complex.I_ne_zero,
      smul_right_inj hn, add_right_inj]
    constructor
    · intro he
      have := congrFun (congrFun he (fun _ => 0)) (fun _ => 1)
      simpa [power, x, z] using this
    · intro he
      rw [he]
  · obtain ⟨j⟩ := Fin.pos_iff_nonempty.mp hm.pos
    rw [hu, hu, odd_exchange _ hw, odd_exchange _ hw,
      ← odd_exchange _ (partner_sign j), ← odd_exchange _ (partner_sign j)]
    exact partner_readout hm j

theorem ClassicalOnly.not_private (h : ClassicalOnly s t) : ¬ Private s t := by
  obtain ⟨u,_,a,b⟩ := h.2.2
  intro hp
  rw [hp _ _ y_states.1 y_states.2.2.1 y_states.2.1 y_states.2.2.2, b] at a
  exact zero_ne_one a

inductive AccessLevel where
  | recover
  | hidden
  | classicalBit
  deriving DecidableEq

def classify (s t : Labels m) : AccessLevel :=
  if ∀ i, i ∈ s ∨ i ∈ t then
    if ∃ i, i ∈ s ∧ i ∈ t then .recover
    else if Odd m ∧ Odd s.card then .classicalBit else .hidden
  else .hidden

theorem classify_spec (s t : Labels m) :
    match classify s t with
    | .recover => Recoverable s t
    | .hidden => Private s t
    | .classicalBit => ClassicalOnly s t := by
  cases m with
  | zero =>
    have h : Covers s t := fun i => Fin.elim0 i
    have hp : ¬ CompletePair s t := fun ⟨i,_⟩ => Fin.elim0 i
    have he : classify s t = .hidden := by simp [classify]
    rw [he]
    exact halves_private h hp (by simp)
  | succ n =>
    unfold classify
    split_ifs with hc hp h
    · exact full_recovery hc hp
    · exact halves_classical hc hp h.1 h.2
    · exact halves_private hc hp h
    · exact missing_private hc

theorem classify_iff (s t : Labels m) :
    (Recoverable s t ↔ classify s t = .recover) ∧
    (Private s t ↔ classify s t = .hidden) ∧
    (ClassicalOnly s t ↔ classify s t = .classicalBit) := by
  have h := classify_spec s t
  cases he : classify s t <;> rw [he] at h
  · change Recoverable s t at h
    simp [h, show ¬Private s t from fun hp => collision_excludes hp.collision h,
      show ¬ClassicalOnly s t from fun hp => collision_excludes hp.1 h]
  · change Private s t at h
    simp [h, collision_excludes h.collision, show ¬ClassicalOnly s t from fun a => a.not_private h]
  · change ClassicalOnly s t at h
    simp [h, h.not_private, collision_excludes h.1]

theorem recoverable_iff : Recoverable s t ↔ Covers s t ∧ CompletePair s t := by
  rw [(classify_iff s t).1]
  unfold classify Covers CompletePair
  split_ifs <;> simp_all

theorem private_iff : Private s t ↔
    ¬ Covers s t ∨ (¬ CompletePair s t ∧ ¬ (Odd m ∧ Odd s.card)) := by
  rw [(classify_iff s t).2.1]
  unfold classify Covers CompletePair
  split_ifs <;> simp_all

theorem intermediate_iff : ClassicalOnly s t ↔
    Covers s t ∧ ¬ CompletePair s t ∧ Odd m ∧ Odd s.card := by
  rw [(classify_iff s t).2.2]
  unfold classify Covers CompletePair
  split_ifs <;> simp_all

variable {s' t' : Labels m}

theorem Recoverable.mono (h : Recoverable s t) (a : s ⊆ s') (b : t ⊆ t') :
    Recoverable s' t' := by
  obtain ⟨hc,j,hj,hk⟩ := recoverable_iff.mp h
  exact recoverable_iff.mpr ⟨fun i => (hc i).imp (@a i) (@b i),j,a hj,b hk⟩

theorem Private.mono (h : Private s' t') (a : s ⊆ s') (b : t ⊆ t') : Private s t := by
  rw [private_iff] at *
  by_cases hc : Covers s t
  · have hd : Covers s' t' := fun i => (hc i).imp (@a i) (@b i)
    obtain ⟨hp,ho⟩ := h.resolve_left (not_not.mpr hd)
    have he : s = s' := Finset.Subset.antisymm a fun i hi =>
      (hc i).resolve_right fun ht => hp ⟨i,hi,b ht⟩
    exact Or.inr ⟨fun ⟨i,hs,ht⟩ => hp ⟨i,a hs,b ht⟩, he.symm ▸ ho⟩
  · exact Or.inl hc

end
end QuantumSemantics.Encryption
