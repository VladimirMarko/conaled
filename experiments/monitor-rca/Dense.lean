import Instances

/-! Dense word enumeration and construction of exact prefix tests in RCA₀. -/
namespace ReverseMath.Monitor
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def Bit (b : V) := b = 0 ∨ b = 1

lemma split_number (n : V) : ∃ m b, Bit b ∧ n = m + m + b := by
  induction n using ISigma1.sigma1_succ_induction with
  | zero => exact ⟨0, 0, .inl rfl, by simp⟩
  | succ n ih =>
    obtain ⟨m, b, h, rfl⟩ := ih
    rcases h with rfl | rfl
    · exact ⟨m, 1, .inr rfl, by simp⟩
    · exact ⟨m + 1, 0, .inl rfl, by simp; ac_rfl⟩
  | hP => unfold Bit; definability

variable (𝔐 : Model) [RCA₀ 𝔐]

/-- The state stores the quotient and remainder upon division by two. -/
theorem halves :
    ∃ f ∈ 𝔐.funs, ∀ (n b : 𝔐.N), Bit b → f (n + n + b) = ⟪n, b⟫ := by
  obtain ⟨f, hf, h0, hs⟩ := RCA₀.primrec (𝔐 := 𝔐) ⟪0, 0⟫ (g := fun _ p ↦
    if π₂ p = 0 then ⟪π₁ p, 1⟫ else ⟪π₁ p + 1, 0⟫)
  have he (n : 𝔐.N) : f (n + n) = ⟪n, 0⟫ := by
    refine RCA₀.induction (𝔐 := 𝔐) (P := fun i ↦ f (i + i) = ⟪i, 0⟫) (by simpa using h0)
      (fun i h ↦ ?_) n
    rw [show i + 1 + (i + 1) = i + i + 1 + 1 by ac_rfl, hs, hs, h]
    simp
  refine ⟨f, hf, fun n b h ↦ ?_⟩
  rcases h with rfl | rfl
  · simpa using he n
  · rw [hs, he]
    simp

noncomputable def truth : V := neg (both 0 (neg 0))
noncomputable def literalBit (b : V) := if b = 1 then (0 : V) else neg 0

/-- At index n, d gives the word and f the formula testing that prefix.
The final tautology occupies one extra bit of the window. -/
structure Dense where
  d : 𝔐.N → 𝔐.N
  f : 𝔐.N → 𝔐.N
  dm : d ∈ 𝔐.funs
  fm : f ∈ 𝔐.funs
  nil : d 0 = ∅
  taut : f 0 = truth
  cons : ∀ n b, Bit b →
    let s := d (n + n + b + 1)
    Arithmetic.Seq s ∧ lh s = lh (d n) + 1 ∧ znth s 0 = b ∧
      (∀ i < lh (d n), znth s (i + 1) = znth (d n) i) ∧
      f (n + n + b + 1) = both (literalBit b) (step (f n))

theorem dense_exists : Nonempty (Dense 𝔐) := by
  obtain ⟨u, hu, he⟩ := halves 𝔐
  obtain ⟨prepend, hp, hpre⟩ := RCA₀.exists_seq_fun (𝔐 := 𝔐)
    (l := fun p ↦ lh (π₂ p) + 1)
    (g := fun p i ↦ if i = 0 then π₁ p else znth (π₂ p) (i - 1))
  let g := fun (k r : 𝔐.N) ↦
    let p := u (k - 1)
    let a := znth r (π₁ p)
    if k = 0 then ⟪∅, truth⟫
    else ⟪prepend ⟪π₂ p, π₁ a⟫, both (literalBit (π₂ p)) (step (π₂ a))⟫
  obtain ⟨f, hf, hist⟩ := RCA₀.exists_rec_history (𝔐 := 𝔐) (g := g)
    (by unfold g truth neg both step literalBit; rm_definability)
  have h0 : f 0 = ⟪∅, truth⟫ := by
    obtain ⟨r, _, _, _, h⟩ := hist 0
    simpa [g] using h
  refine ⟨fun i ↦ π₁ (f i), fun i ↦ π₂ (f i), RCA₀.fun_mem (by rm_definability),
    RCA₀.fun_mem (by rm_definability), by simp [h0], by simp [h0], ?_⟩
  intro n b hb
  obtain ⟨r, _, _, hz, h⟩ := hist (n + n + b + 1)
  have lt : n < n + n + b + 1 := lt_succ_iff_le.mpr (le_self_add.trans le_self_add)
  simp only [g] at h
  simp [he n b hb, hz n lt] at h
  obtain ⟨hs, hl, hv⟩ := hpre ⟪b, π₁ (f n)⟫
  simp at hl hv
  simp only [h]
  simp
  exact ⟨hs, hl, by simpa using hv 0 (zero_le.trans_lt (lt_add_one _)), fun i hi ↦ by
    simpa using hv (i + 1) (add_lt_add_left hi _)⟩

variable {𝔐} (D : Dense 𝔐)

theorem dense_induction {P : 𝔐.N → Prop} (base : P 0)
    (push : ∀ n b, Bit b → P n → P (n + n + b + 1)) (i : 𝔐.N)
    (hd : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) : P i := by
  refine RCA₀.strong_induction (𝔐 := 𝔐) (P := P) ?_ i hd
  intro x ih
  rcases zero_or_succ x with rfl | ⟨m, rfl⟩
  · exact base
  obtain ⟨n, b, hb, rfl⟩ := split_number m
  exact push n b hb (ih n (lt_succ_iff_le.mpr (le_self_add.trans le_self_add)))

theorem Dense.binary (i : 𝔐.N) : IsBinarySeq (D.d i) := by
  have hm := D.dm
  refine dense_induction (𝔐 := 𝔐) (P := fun x ↦ IsBinarySeq (D.d x)) ?_ ?_ i
    (by unfold IsBinarySeq; rm_definability)
  · rw [D.nil]
    exact ⟨seq_empty, by simp⟩
  intro n b hb ih
  obtain ⟨hs, hl, hz, hn, _⟩ := D.cons n b hb
  refine ⟨hs, fun j hj ↦ ?_⟩
  rcases zero_or_succ j with rfl | ⟨k, rfl⟩
  · rw [hz]; exact hb
  · rw [hl, add_lt_add_iff_right] at hj
    rw [hn k hj]
    exact ih.2 k hj

theorem Dense.horizon (H : Horizon 𝔐) (i : 𝔐.N) : H.h (D.f i) = lh (D.d i) := by
  have dm := D.dm
  have fm := D.fm
  have hm := H.mem
  refine dense_induction (𝔐 := 𝔐) (P := fun x ↦ H.h (D.f x) = lh (D.d x)) ?_ ?_ i
  · simp [D.nil, D.taut, truth, H.not, H.and, H.atom]
  intro n b hb ih
  obtain ⟨_, hl, _, _, hf⟩ := D.cons n b hb
  have h : H.h (literalBit b) = 0 := by unfold literalBit; split <;> simp [H.not, H.atom]
  rw [hf, H.and, h, H.next, ih, hl, max_eq_right zero_le]

/-- Grow a code for the final k bits by adding the preceding bit at each step. -/
theorem Dense.covers {s : 𝔐.N} (hs : IsBinarySeq s) : ∃ n, D.d n = s := by
  have hm := D.dm
  have suffix (k : 𝔐.N) : k ≤ lh s → ∃ n, lh (D.d n) = k ∧
      ∀ i < k, znth (D.d n) i = znth s (lh s - k + i) := by
    refine RCA₀.induction (𝔐 := 𝔐) (P := fun k ↦ k ≤ lh s → ∃ n, lh (D.d n) = k ∧
      ∀ i < k, znth (D.d n) i = znth s (lh s - k + i)) ?_ ?_ k
    · exact fun _ ↦ ⟨0, by rw [D.nil, lh_empty], fun i h ↦ (not_neg i h).elim⟩
    intro j ih hj
    obtain ⟨n, hl, hz⟩ := ih ((lt_add_one _).le.trans hj)
    let a := lh s - (j + 1)
    have ha : a + (j + 1) = lh s := sub_add_self_of_le hj
    have hlt : a < lh s := by
      exact (lt_add_one a).trans_le (by
        calc a + 1 ≤ a + j + 1 := add_le_add_left le_self_add _
             _ = lh s := by rw [add_assoc, ha])
    have hbit := hs.2 a hlt
    obtain ⟨_, he, h0, hn, _⟩ := D.cons n _ hbit
    refine ⟨_, he.trans (by rw [hl]), fun i hi ↦ ?_⟩
    rcases zero_or_succ i with rfl | ⟨r, rfl⟩
    · simpa using h0
    rw [add_lt_add_iff_right] at hi
    have sub : lh s - j = a + 1 :=
      sub_remove_left (by rw [add_comm j 1, ← add_assoc] at ha; exact ha.symm)
    rw [hn r (hl.symm ▸ hi), hz r hi, sub]
    change znth s (a + 1 + r) = znth s (a + (r + 1))
    congr 1
    ac_rfl
  obtain ⟨n, hl, hz⟩ := suffix (lh s) le_rfl
  refine ⟨n, (D.binary n).1.ext_znth hs.1 hl fun i hi ↦ ?_⟩
  simpa using hz i (hi.trans_le hl.le)

theorem reads_truth (E : Evaluation 𝔐) (s k : 𝔐.N) : Reads E.r truth s k := by
  simp [truth, E.not, E.and]

theorem reads_bit (E : Evaluation 𝔐) {s k b : 𝔐.N} (hs : IsBinarySeq s)
    (hk : k < lh s) (hb : Bit b) : Reads E.r (literalBit b) s k ↔ znth s k = b := by
  rcases hb with rfl | rfl
  · rw [literalBit, ite_eq_right (by simp), E.not, E.atom s k hk]
    rcases hs.2 k hk with h | h <;> simp [h]
  · simp [literalBit, E.atom s k hk]

theorem Dense.matches_at (E : Evaluation 𝔐) {s : 𝔐.N} (hs : IsBinarySeq s) (i : 𝔐.N) :
    ∀ k < lh s, k + lh (D.d i) < lh s →
      (Reads E.r (D.f i) s k ↔ ∀ j < lh (D.d i), znth s (k + j) = znth (D.d i) j) := by
  have dm := D.dm
  have fm := D.fm
  have em := E.mem
  refine dense_induction (𝔐 := 𝔐) (P := fun x ↦ ∀ k < lh s, k + lh (D.d x) < lh s →
    (Reads E.r (D.f x) s k ↔ ∀ j < lh (D.d x), znth s (k + j) = znth (D.d x) j)) ?_ ?_ i
    (by unfold Reads addr; rm_definability)
  · simp [D.nil, D.taut, reads_truth]
  intro n b hb ih k hk fit
  obtain ⟨_, hl, hz, hn, hf⟩ := D.cons n b hb
  rw [hl, add_comm (lh (D.d n)), ← add_assoc] at fit
  rw [hf, E.and, reads_bit E hs hk hb, E.next, ih (k + 1) (le_self_add.trans_lt fit) fit, hl]
  constructor
  · rintro ⟨h0, ht⟩ j hj
    rcases zero_or_succ j with rfl | ⟨l, rfl⟩
    · rw [hz, add_zero]; exact h0
    rw [add_lt_add_iff_right] at hj
    rw [hn l hj, add_comm l 1, ← add_assoc]
    exact ht l hj
  · intro h
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simpa [hz] using h 0 (zero_le.trans_lt (lt_add_one _))
    rw [add_assoc, add_comm 1 j, h (j + 1) (add_lt_add_left hj _), hn j hj]

theorem Dense.matches_zero (E : Evaluation 𝔐) {s : 𝔐.N} (hs : IsBinarySeq s) (i : 𝔐.N)
    (h : lh (D.d i) < lh s) : Reads E.r (D.f i) s 0 ↔ D.d i ⊆ s := by
  rw [D.matches_at E hs i 0 (zero_le.trans_lt h) (by simpa using h),
    (D.binary i).1.subset_iff hs.1, and_iff_right h.le]
  simp only [zero_add, eq_comm]

theorem Dense.injective : Function.Injective D.d := by
  have hm := D.dm
  have distinct (i : 𝔐.N) : ∀ j < i, D.d i ≠ D.d j := by
    refine dense_induction (𝔐 := 𝔐) (P := fun x ↦ ∀ j < x, D.d x ≠ D.d j)
      (fun j h ↦ (not_neg j h).elim) ?_ i
    intro n b hb ih j hj eq
    obtain ⟨_, hl, hz, hn, _⟩ := D.cons n b hb
    rcases zero_or_succ j with rfl | ⟨k, rfl⟩
    · rw [eq, D.nil, lh_empty] at hl
      exact (zero_le.trans_lt (lt_add_one _)).ne hl
    obtain ⟨m, c, hc, rfl⟩ := split_number k
    obtain ⟨_, hl', hz', hn', _⟩ := D.cons m c hc
    have bits : b = c := by rw [← hz, eq, hz']
    subst c
    have hmn : m < n := by
      by_contra! h
      exact (not_le.mpr hj) (add_le_add_left (add_le_add_left (add_le_add h h) _) _)
    apply ih m hmn
    rw [eq, hl'] at hl
    have he := (add_right_cancel hl).symm
    refine (D.binary n).1.ext_znth (D.binary m).1 he fun i hi ↦ ?_
    rw [← hn i hi, eq, hn' i (hi.trans_le he.le)]
  intro i j h
  rcases lt_trichotomy i j with he | he | he
  · exact (distinct j i he h.symm).elim
  · exact he
  · exact (distinct i j he h).elim

/-- Extend the inverse by zero on malformed words. Its graph belongs to the model. -/
theorem Dense.encoder :
    ∃ enc ∈ 𝔐.funs, (∀ i, enc (D.d i) = i) ∧ ∀ s, IsBinarySeq s → D.d (enc s) = s := by
  classical
  have dm := D.dm
  let enc := fun s ↦ if h : IsBinarySeq s then Classical.choose (D.covers h) else 0
  have good (s : 𝔐.N) (hs : IsBinarySeq s) : D.d (enc s) = s := by
    unfold enc
    rw [dite_eq_left hs]
    exact Classical.choose_spec (D.covers hs)
  have hd : 𝔐.DefinableRel (𝚺⁰ 1) fun i s ↦
      (IsBinarySeq s ∧ D.d i = s) ∨ (¬IsBinarySeq s ∧ i = 0) := by
    unfold IsBinarySeq
    rm_definability
  refine ⟨enc, RCA₀.fun_mem ?_, fun i ↦ D.injective (good _ (D.binary i)), good⟩
  refine hd.of_iff fun v ↦ ?_
  change (IsBinarySeq (v 1) ∧ D.d (v 0) = v 1 ∨ ¬IsBinarySeq (v 1) ∧ v 0 = 0) ↔
    v 0 = enc (v 1)
  by_cases hs : IsBinarySeq (v 1)
  · simp only [hs, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun h ↦ D.injective (h.trans (good _ hs).symm), fun h ↦ h.symm ▸ good _ hs⟩
  · simp [hs, enc]

end ReverseMath.Monitor
