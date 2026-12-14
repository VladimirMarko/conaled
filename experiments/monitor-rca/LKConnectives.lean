import LKBranch

/-! The branch interprets each connective. Number witnesses range over terms.
For set witnesses we use only bounded atoms naming sets. -/

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {p q : P}

lemma pure {Γ : Q} (h : ∀ s f, Nonempty (D (Γ.map (liftNames s f)))) : Refuted Γ := by
  intro s f
  refine ⟨0, by simp, ?_⟩
  simpa [Multiset.tilde_def] using h s f

@[simp] lemma lift_neg (s f : ℕ → ℕ) (p : P) : liftNames s f (∼p) = ∼liftNames s f p := by
  simp [liftNames]

lemma dual (p : P) : Nonempty (D ⦃p, ∼p⦄) := ⟨⟨.identity, .identity⟩⟩

namespace Branch
variable (b : Branch)

theorem pair (h : ∀ s f, Nonempty (D ⦃liftNames s f p, liftNames s f q⦄))
    (x : b.rejects p) (y : b.rejects q) : False := by
  apply b.finite ⦃p, q⦄ (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
  exact pure fun s f => by rw [Multiset.map_add, Multiset.map_atom, Multiset.map_atom];exact h s f

@[simp] theorem neg (p : P) : b.rejects (∼p) ↔ ¬b.rejects p := by
  constructor
  · intro y x
    exact b.pair (fun s f => by rw [lift_neg];exact dual _) x y
  · intro h
    exact Or.resolve_left (b.done (.inl p)) h

@[simp] theorem top : ¬ b.rejects ⊤ := by
  intro h
  apply b.finite ⦃⊤⦄ (by simpa)
  apply pure
  intro s f
  rw [Multiset.map_atom]
  exact ⟨⟨.verum, .verum⟩⟩

theorem closed (p : SecondOrder.Sentence ℒₒᵣ) (h : p ∈ Deduction.rca₀Calculus.theory) :
    ¬ b.rejects (emb p) := by
  intro x
  apply b.finite ⦃emb p⦄ (by simpa)
  intro s f
  refine ⟨⦃p⦄, by simpa using h, ?_⟩
  rw [Multiset.map_atom, lift_emb, Multiset.tilde_atom, Multiset.map_atom]
  have e : emb (∼p) = ∼emb p := by simp [emb]
  rw [e]
  exact dual _

theorem disj (p q : P) : b.rejects (p ⋎ q) ↔ b.rejects p ∧ b.rejects q := by
  constructor
  · intro x
    constructor
    · by_contra h
      refine b.pair ?_ ((b.neg _).mpr h) x
      intro s f
      simp only [lift_neg]
      let a := liftNames s f p
      let c := liftNames s f q
      obtain ⟨d⟩ := dual a
      rw [add_comm] at d
      let u : D (⦃∼a⦄ + ⦃a⦄ + ⦃c⦄) := ⟨.weakening d.val, .weakening d.property⟩
      rw [add_assoc] at u
      exact ⟨⟨.or u.val, .or u.property⟩⟩
    · by_contra h
      refine b.pair ?_ ((b.neg _).mpr h) x
      intro s f
      simp only [lift_neg]
      let a := liftNames s f p
      let c := liftNames s f q
      obtain ⟨d⟩ := dual c
      rw [add_comm] at d
      let u : D (⦃∼c⦄ + ⦃c⦄ + ⦃a⦄) := ⟨.weakening d.val, .weakening d.property⟩
      rw [add_assoc, add_comm ⦃c⦄] at u
      exact ⟨⟨.or u.val, .or u.property⟩⟩
  · rintro ⟨x, y⟩
    by_contra h
    have z := (b.neg _).mpr h
    apply b.finite ⦃p, q, ∼(p ⋎ q)⦄ (by
      intro a ha; simp at ha; rcases ha with (rfl | rfl) | rfl <;> assumption)
    apply pure
    intro s f
    simp only [Multiset.map_add, Multiset.map_atom, lift_neg]
    let a := liftNames s f p
    let c := liftNames s f q
    obtain ⟨d⟩ := dual a
    obtain ⟨e⟩ := dual c
    let u : D (⦃a, ∼a⦄ + ⦃c⦄) := ⟨.weakening d.val, .weakening d.property⟩
    let v : D (⦃c, ∼c⦄ + ⦃a⦄) := ⟨.weakening e.val, .weakening e.property⟩
    rw [add_right_comm] at u
    rw [add_right_comm, add_comm ⦃c⦄] at v
    exact ⟨⟨.and u.val v.val, .and u.property v.property⟩⟩

theorem conj (p q : P) : b.rejects (p ⋏ q) ↔ b.rejects p ∨ b.rejects q := by
  have h := b.disj (∼p) (∼q)
  change b.rejects (∼(p ⋏ q)) ↔ _ at h
  simp only [neg] at h
  tauto

theorem ex_num (p : F 0 1) : b.rejects (∃¹ p) ↔ ∀ t : T, b.rejects (p/[t]) := by
  constructor
  · intro x t
    by_contra h
    refine b.pair (p := ∼(p/[t])) ?_ ((b.neg _).mpr h) x
    intro s f
    rw [lift_neg, lift_sub_num]
    obtain ⟨d⟩ := dual ((liftNames s f p)/[FirstOrder.Rew.rewriteMap f t])
    rw [add_comm] at d
    have l : liftNames s f (∃¹ p) = ∃¹ liftNames s f p := by simp [liftNames]
    rw [l]
    exact ⟨⟨.exs₁ (t := FirstOrder.Rew.rewriteMap f t) d.val, .exs₁ d.property⟩⟩
  · intro h
    rcases (show b.rejects (∼(∀¹ ∼p)) ∨ ∃ i : ℕ, b.rejects ((∼p)/[&i])
        from b.done (.inr (.inl (∼p)))) with a | ⟨i, hi⟩
    · simpa using a
    · rw [show (∼p)/[&i] = ∼(p/[&i]) by simp, neg] at hi
      exact False.elim (hi (h (&i)))

theorem ex_set (p : F 1 0) : b.rejects (∃² p) ↔ ∀ i : ℕ, b.rejects (p/⟦atom i⟧) := by
  constructor
  · intro x i
    by_contra h
    refine b.pair (p := ∼(p/⟦atom i⟧)) ?_ ((b.neg _).mpr h) x
    intro s f
    rw [lift_neg, lift_sub_set]
    obtain ⟨d⟩ := dual ((liftNames s f p)/⟦atom (s i)⟧)
    rw [add_comm] at d
    have l : liftNames s f (∃² p) = ∃² liftNames s f p := by simp [liftNames]
    rw [l]
    have w : Deduction.rca₀Calculus.comprehension (atom (s i)) := by
      change (𝚺⁰ 0).Mem (atom (s i))
      exact FormulaClass.mem_of_isBounded (.fvar _ _)
    exact ⟨⟨.exs₂ (ψ := atom (s i)) d.val, .exs₂ d.property w⟩⟩
  · intro h
    rcases (show b.rejects (∼(∀² ∼p)) ∨ ∃ i : ℕ, b.rejects ((∼p)/⟦atom i⟧)
        from b.done (.inr (.inr (∼p)))) with a | ⟨i, hi⟩
    · simpa using a
    · rw [show (∼p)/⟦atom i⟧ = ∼(p/⟦atom i⟧) by simp, neg] at hi
      exact False.elim (hi (h i))

theorem all_num (p : F 0 1) : b.rejects (∀¹ p) ↔ ∃ t : T, b.rejects (p/[t]) := by
  have h := b.ex_num (∼p)
  change b.rejects (∼(∀¹ p)) ↔ _ at h
  rw [neg] at h
  simpa using not_congr h

theorem all_set (p : F 1 0) : b.rejects (∀² p) ↔ ∃ i : ℕ, b.rejects (p/⟦atom i⟧) := by
  have h := b.ex_set (∼p)
  change b.rejects (∼(∀² p)) ↔ _ at h
  rw [neg] at h
  simpa using not_congr h

end Branch

end ReverseMath.Monitor.Restricted
