import Monitor

/-! Graphs for horizons and finite-window evaluation of simple temporal formulas. -/
namespace ReverseMath.Monitor
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Code zero reads the current bit. Split the predecessor of any positive code into a pair.
The two zero tests distinguish the three connectives. -/
noncomputable def neg (x : V) := ⟪0, x⟫ + 1
noncomputable def step (x : V) := ⟪x + 1, 0⟫ + 1
noncomputable def both (x y : V) := ⟪x + 1, y + 1⟫ + 1

theorem cases_code (c : V) :
    c = 0 ∨ (∃ x, c = neg x) ∨ (∃ x, c = step x) ∨ ∃ x y, c = both x y := by
  rcases zero_or_succ c with h | ⟨p, rfl⟩
  · exact .inl h
  rw [← pair_unpair p]
  rcases zero_or_succ (π₁ p) with h | ⟨x, h⟩
  · exact .inr (.inl ⟨π₂ p, by rw [h]; rfl⟩)
  rcases zero_or_succ (π₂ p) with h'|⟨y, h'⟩
  · exact .inr (.inr (.inl ⟨x, by rw [h, h']; rfl⟩))
  · exact .inr (.inr (.inr ⟨x, y, by rw [h, h']; rfl⟩))

lemma neg_lt (x : V) : x < neg x :=
  (le_pair_right _ _).trans_lt (lt_add_one _)

lemma step_lt (x : V) : x < step x :=
  (lt_add_one _).trans_le ((le_pair_left _ _).trans (lt_add_one _).le)

lemma left_lt (x y : V) : x < both x y :=
  (lt_add_one _).trans_le ((le_pair_left _ _).trans (lt_add_one _).le)

lemma right_lt (x y : V) : y < both x y :=
  (lt_add_one _).trans_le ((le_pair_right _ _).trans (lt_add_one _).le)

variable (𝔐 : Model) [RCA₀ 𝔐]

structure Horizon where
  h : 𝔐.N → 𝔐.N
  mem : h ∈ 𝔐.funs
  atom : h 0 = 0
  not : ∀ x, h (neg x) = h x
  next : ∀ x, h (step x) = h x + 1
  and : ∀ x y, h (both x y) = max (h x) (h y)

theorem horizon_exists : Nonempty (Horizon 𝔐) := by
  let g := fun (c r : 𝔐.N) ↦
    let a := π₁ (c - 1)
    let b := π₂ (c - 1)
    let l := znth r (a - 1)
    let d := znth r (b - 1)
    if c = 0 then 0 else if a = 0 then znth r b else if b = 0 then l + 1
      else if l ≤ d then d else l
  obtain ⟨f, hf, he⟩ := RCA₀.exists_rec_history (𝔐 := 𝔐) (g := g)
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · obtain ⟨s, _, _, _, hs⟩ := he 0
    simpa [g] using hs
  · intro x
    obtain ⟨s, _, _, hz, hs⟩ := he (neg x)
    rw [hs]
    simp [g, neg, hz x (neg_lt x)]
  · intro x
    obtain ⟨s, _, _, hz, hs⟩ := he (step x)
    rw [hs]
    simp [g, step, hz x (step_lt x)]
  · intro x y
    obtain ⟨s, _, _, hz, hs⟩ := he (both x y)
    rw [hs]
    simp [g, both, hz x (left_lt x y), hz y (right_lt x y), max_def]

/-- Store the remaining length so advancing to the next bit decreases the address.
A read at or beyond the end is never used to certify a fitting window. -/
noncomputable def addr (c s k : V) := ⟪c, ⟪s, lh s - k⟫⟫

lemma smaller {x c : V} (h : x < c) (s k : V) : addr x s k < addr c s k :=
  pair_lt_pair_left h _

lemma earlier (x s k : V) : addr x s (k + 1) < addr (step x) s k := by
  unfold addr
  rw [← Arithmetic.sub_sub]
  exact (pair_le_pair_right _ (pair_le_pair_right _ (Arithmetic.sub_le_self _ _))).trans_lt
    (pair_lt_pair_left (step_lt x) _)

def Reads (r : V → V) (c s k : V) : Prop := r (addr c s k) = 1

structure Evaluation where
  r : 𝔐.N → 𝔐.N
  mem : r ∈ 𝔐.funs
  atom : ∀ s k, k < lh s → (Reads r 0 s k ↔ znth s k = 1)
  not : ∀ x s k, Reads r (neg x) s k ↔ ¬Reads r x s k
  next : ∀ x s k, Reads r (step x) s k ↔ Reads r x s (k + 1)
  and : ∀ x y s k, Reads r (both x y) s k ↔ Reads r x s k ∧ Reads r y s k

/-- History recursion supplies all earlier answers in one number-coded record. -/
theorem evaluation_exists : Nonempty (Evaluation 𝔐) := by
  let g := fun (p r : 𝔐.N) ↦
    let c := π₁ p
    let s := π₁ (π₂ p)
    let z := π₂ (π₂ p)
    let a := π₁ (c - 1)
    let b := π₂ (c - 1)
    if c = 0 then znth s (lh s - z)
    else if a = 0 then if znth r ⟪b, π₂ p⟫ = 1 then 0 else 1
    else if b = 0 then znth r ⟪a - 1, ⟪s, z - 1⟫⟫
    else if znth r ⟪a - 1, π₂ p⟫ = 1 ∧ znth r ⟪b - 1, π₂ p⟫ = 1 then 1 else 0
  obtain ⟨f, hf, he⟩ := RCA₀.exists_rec_history (𝔐 := 𝔐) (g := g)
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro s k hk
    obtain ⟨r, _, _, _, hr⟩ := he (addr 0 s k)
    have sub : lh s - (lh s - k) = k := sub_remove_left (add_tsub_self_of_le hk.le).symm
    unfold Reads
    rw [hr]
    simp [g, addr, sub]
  · intro x s k
    obtain ⟨r, _, _, hz, hr⟩ := he (addr (neg x) s k)
    have e := hz _ (smaller (neg_lt x) s k)
    unfold Reads
    rw [hr, ← e]
    simp [g, addr, neg]
  · intro x s k
    obtain ⟨r, _, _, hz, hr⟩ := he (addr (step x) s k)
    have e := hz _ (earlier x s k)
    unfold Reads
    rw [hr, ← e]
    simp [g, addr, step, Arithmetic.sub_sub]
  · intro x y s k
    obtain ⟨r, _, _, hz, hr⟩ := he (addr (both x y) s k)
    have l := hz _ (smaller (left_lt x y) s k)
    have d := hz _ (smaller (right_lt x y) s k)
    unfold Reads
    rw [hr, ← l, ← d]
    simp [g, addr, both]

variable {𝔐}

/-- Every internal horizon satisfying the four equations agrees, even on
codes above every standard numeral in a nonstandard model. -/
theorem horizon_eq (H K : Horizon 𝔐) : H.h = K.h := by
  have hm := H.mem
  have km := K.mem
  funext c
  refine RCA₀.strong_induction (𝔐 := 𝔐) (P := fun x ↦ H.h x = K.h x) ?_ c
  intro x ih
  rcases cases_code x with rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
  · rw [H.atom, K.atom]
  · rw [H.not, K.not, ih u (neg_lt u)]
  · rw [H.next, K.next, ih u (step_lt u)]
  · rw [H.and, K.and, ih u (left_lt u v), ih v (right_lt u v)]

/-- Changing the evaluator and extending the input both preserve the
answer wherever the smaller input covers the horizon. -/
theorem agreement (H : Horizon 𝔐) (E G : Evaluation 𝔐) {s t : 𝔐.N}
    (hs : Arithmetic.Seq s) (ht : Arithmetic.Seq t) (hts : t ⊆ s) (c : 𝔐.N) :
    ∀ k < lh t, k + H.h c < lh t → (Reads E.r c t k ↔ Reads G.r c s k) := by
  have hm := H.mem
  have em := E.mem
  have gm := G.mem
  refine RCA₀.strong_induction (𝔐 := 𝔐)
    (P := fun x ↦ ∀ k < lh t, k + H.h x < lh t → (Reads E.r x t k ↔ Reads G.r x s k))
    ?_ c (by unfold Reads addr; rm_definability)
  intro x ih k hk h
  rcases cases_code x with rfl | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
  · rw [E.atom t k hk, G.atom s k (hk.trans_le (ht.lh_le_of_subset hs hts)),
      ht.znth_eq_of_subset hs hts hk]
  · rw [E.not, G.not]
    rw [H.not] at h
    exact not_congr (ih u (neg_lt u) k hk h)
  · rw [E.next, G.next]
    rw [H.next, add_comm (H.h u), ← add_assoc] at h
    exact ih u (step_lt u) (k + 1) (le_self_add.trans_lt h) h
  · rw [E.and, G.and]
    rw [H.and] at h
    exact and_congr (ih u (left_lt u v) k hk ((add_le_add_right (le_max_left _ _) _).trans_lt h))
      (ih v (right_lt u v) k hk ((add_le_add_right (le_max_right _ _) _).trans_lt h))

end ReverseMath.Monitor
