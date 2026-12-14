import LKFresh

/-! Build a branch in countably many steps. Each task decides one formula or
provides a counterexample if a universal formula can fail. -/

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {n N : ℕ}

noncomputable def number {α : Type} [Countable α] : α → ℕ :=
  @Encodable.encode α (Encodable.ofCountable α)

@[simp] lemma number_eq {α : Type} [Countable α] (x y : α) :
    number x = number y ↔ x = y :=
  (@Encodable.encode_injective α (Encodable.ofCountable α)).eq_iff

abbrev PredCode (n : ℕ) := Σ k : ℕ, (ℒₒᵣ).Rel k × (Fin k → Semiterm ℒₒᵣ ℕ n)
/-- This classical injection supplies an enumeration only. It is external to RCA₀. -/
noncomputable def code : {N n : ℕ} → F N n → ℕ
  | _, n, .rel r v => number (0, number ((⟨_, r, v⟩ : PredCode n)))
  | _, n, .nrel r v => number (1, number ((⟨_, r, v⟩ : PredCode n)))
  | _, _, .bvar x t => number (2, number (x, t))
  | _, _, .nbvar x t => number (3, number (x, t))
  | _, _, .fvar x t => number (4, number (x, t))
  | _, _, .nfvar x t => number (5, number (x, t))
  | _, _, .verum => number (6, number (0))
  | _, _, .falsum => number (7, number (0))
  | _, _, .and p q => number (8, number (code p, code q))
  | _, _, .or p q => number (9, number (code p, code q))
  | _, _, .all₁ p => number (10, number (code p))
  | _, _, .exs₁ p => number (11, number (code p))
  | _, _, .all₂ p => number (12, number (code p))
  | _, _, .exs₂ p => number (13, number (code p))

theorem code_inj (p q : F N n) (e : code p = code q) : p = q := by
  induction p <;> cases q <;> simp [code] at e
  case rel.rel | nrel.nrel =>
    obtain ⟨rfl, h⟩ := e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
    rfl
  all_goals first
    | rfl
    | obtain ⟨rfl, rfl⟩ := e; rfl
    | obtain ⟨a, b⟩ := e; congr 1 <;> solve_by_elim
    | congr 1; solve_by_elim

theorem enumerable {N n : ℕ} : Countable (F N n) := ⟨code, fun _ _ => code_inj _ _⟩

end ReverseMath.Monitor.Restricted

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

abbrev Task := P ⊕ F 0 1 ⊕ F 1 0

def Done (S : P → Prop) : Task → Prop
  | .inl p => S p ∨ S (∼p)
  | .inr (.inl p) => S (∼(∀¹ p)) ∨ ∃ i, S (p/[&i])
  | .inr (.inr p) => S (∼(∀² p)) ∨ ∃ i, S (p/⟦atom i⟧)

theorem done_mono {S U : P → Prop} (h : ∀ x, S x → U x) (t : Task) (d : Done S t) : Done U t := by
  rcases t with p | p | p <;> simp only [Done] at d ⊢
  · exact d.imp (h _) (h _)
  all_goals exact d.imp (h _) (fun ⟨i, e⟩ => ⟨i, h _ e⟩)

abbrev Stage := {Γ : Q // ¬ Refuted Γ}

theorem advance (x : Stage) (t : Task) :
    ∃ y : Stage, x.val ⊆ y.val ∧ Done (· ∈ y.val) t := by
  rcases t with p | p | p
  · rcases decide_name x.property p with e | e
    · exact ⟨⟨_, e⟩, Multiset.subset_add_left, .inl (by simp)⟩
    · exact ⟨⟨_, e⟩, Multiset.subset_add_left, .inr (by simp)⟩
  · rcases decide_name x.property (∀¹ p) with e | e
    · obtain ⟨i, h⟩ := fresh_num p e
      exact ⟨⟨_, h⟩, Multiset.subset_add_left, .inr ⟨i, by simp⟩⟩
    · exact ⟨⟨_, e⟩, Multiset.subset_add_left, .inl (by simp)⟩
  · rcases decide_name x.property (∀² p) with e | e
    · obtain ⟨i, h⟩ := fresh_set p e
      exact ⟨⟨_, h⟩, Multiset.subset_add_left, .inr ⟨i, by simp⟩⟩
    · exact ⟨⟨_, e⟩, Multiset.subset_add_left, .inl (by simp)⟩

/-- Every finite subset survives. The three kinds of tasks suffice even if a
quantifier is processed before its truth value is decided. -/
structure Branch where
  rejects : P → Prop
  finite : ∀ Γ : Q, (∀ x ∈ Γ, rejects x) → ¬ Refuted Γ
  done : ∀ t, Done rejects t

theorem extend {p : P} (h : ¬ Refuted ⦃p⦄) : ∃ b : Branch, b.rejects p := by
  let : ∀ {N n}, Countable (F N n) := @enumerable
  let : Nonempty Task := ⟨.inl p⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Task
  let x : ℕ → Stage := Nat.rec ⟨_, h⟩ (fun i z => (advance z (e i)).choose)
  have step (i : ℕ) : (x i).val ⊆ (x (i+1)).val ∧ Done (· ∈ (x (i+1)).val) (e i) :=
    (advance (x i) (e i)).choose_spec
  have inc {i j : ℕ} (hij : i ≤ j) : (x i).val ⊆ (x j).val := by
    induction hij with
    | refl => exact fun _ h => h
    | step h ih => exact fun _ u => (step _).1 (ih u)
  let S (q : P) := ∃ i, q ∈ (x i).val
  refine ⟨⟨S, ?_, ?_⟩, 0, ?_⟩
  · intro Γ a
    have b : ∃ i, Γ ⊆ (x i).val := by
      induction Γ using Multiset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | cons q Γ ih =>
        obtain ⟨i, hi⟩ := ih (fun y hy => a y (by simp [hy]))
        obtain ⟨j, hj⟩ := a q (by simp)
        refine ⟨max i j, ?_⟩
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | m
        · exact inc (le_max_right i j) hj
        · exact inc (le_max_left i j) (hi m)
    obtain ⟨i, u⟩ := b
    exact fun r => (x i).property (r.mono u)
  · intro t
    obtain ⟨i, rfl⟩ := he t
    exact done_mono (fun _ m => ⟨i+1, m⟩) _ (step i).2
  · exact (by simp : p ∈ (⦃p⦄ : Q))

end ReverseMath.Monitor.Restricted
