import LKConnectives

/-! Raw countermodel without an identity requirement on arithmetic equality.
Atomic set membership is interpreted on terms themselves. -/

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {N n k K : ℕ}

theorem depth_rew (w : FirstOrder.SyntacticRew ℒₒᵣ n k) (p : F N n) :
    (w ▹ p).complexity = p.complexity := by
  induction p using SecondOrder.Semiformula.rec' generalizing k <;>
    simp [*, SecondOrder.Semiformula.rew_rel, SecondOrder.Semiformula.rew_nrel]

theorem depth_app (p : F N n) (w : SecondOrder.Rew ℒₒᵣ ℕ N ℕ K ℕ)
    (h : SimpleMap w) (j : ∀ i, w.fv i = SecondOrder.Semiformula.fvar i #0) :
    (w.app p).complexity = p.complexity := by
  induction p using SecondOrder.Semiformula.rec' generalizing K
  case hBvar x t | hNbvar x t => rcases h x with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [hy]
  all_goals simp [*, simple_q h]

theorem depth_set (p : F 1 0) (i : ℕ) : (p/⟦atom i⟧).complexity = p.complexity := by
  apply depth_app _ _ _ (fun _ => rfl)
  intro x
  exact .inr ⟨i, by rw [Subsingleton.elim x (0 : Fin 1)]; rfl⟩

namespace Branch
variable (b : Branch)

def named (i : ℕ) : Set T := { t | ¬ b.rejects (.fvar i t) }

/-- The sets are exactly extensions of set names. They can coincide. -/
def world : SecondOrder.Tarski.Struc.{0, 0} ℒₒᵣ where
  Dom := T
  nonempty := ⟨&0⟩
  struc := ⟨fun _ r v => .func r v, fun _ r v => ¬ b.rejects (.rel r v)⟩
  sets := Set.range b.named

def Holds {N n : ℕ} (p : F N n) (E : Fin N → Set b.world.Dom) (e : Fin n → b.world.Dom) :=
  p.Eval b.world.sets b.named Semiterm.fvar E e

@[simp] lemma val (t : T) :
    Semiterm.val (M := b.world.Dom) ![] Semiterm.fvar t = t := by
  induction t with
  | bvar i => exact i.elim0
  | fvar => rfl
  | func r v ih =>
    erw [Semiterm.val_func]
    exact congrArg (Semiterm.func r) (funext ih)

lemma number_instance (p : F 0 1) (t : T) : b.Holds (p/[t]) ![] ![] ↔ b.Holds p ![] ![t] := by
  unfold Holds FirstOrder.Rewriting.subst
  erw [eval_rew]
  refine iff_of_eq (congrArg₂ (fun f e => p.Eval b.world.sets b.named f ![] e) ?_ ?_)
  · funext i; rfl
  · funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    simp [val]
    rfl

lemma set_instance (p : F 1 0) (i : ℕ) : b.Holds (p/⟦atom i⟧) ![] ![] ↔ b.Holds p ![b.named i] ![] := by
  unfold Holds SecondOrder.Semiproposition.subst₁
  erw [eval_app]
  refine iff_of_eq (congrArg₂ (fun s E => p.Eval b.world.sets s Semiterm.fvar E ![]) ?_ ?_)
  · funext x; ext t; rfl
  · funext x
    rw [Subsingleton.elim x (0 : Fin 1)]
    ext t
    simp [atom]
    rfl

lemma relation {a : ℕ} (r : (ℒₒᵣ).Rel a) (v : Fin a → T) :
    b.Holds (.rel r v) ![] ![] ↔ ¬ b.rejects (.rel r v) := by
  have e : (Semiterm.val (M := b.world.Dom) ![] Semiterm.fvar ∘ v) = v :=
    funext fun i => b.val (v i)
  exact iff_of_eq (congrArg (fun w => ¬ b.rejects (.rel r w)) e)

lemma member (i : ℕ) (t : T) :
    b.Holds (.fvar i t) ![] ![] ↔ ¬ b.rejects (.fvar i t) :=
  iff_of_eq (congrArg (fun w => ¬ b.rejects (.fvar i w)) (b.val t))

/-- Induct on logical depth. Neither term substitution nor instantiation by a
set name increases the depth of the body. -/
lemma truth (p : P) : b.Holds p ![] ![] ↔ ¬ b.rejects p := by
  suffices ∀ k (q : P), q.complexity < k → (b.Holds q ![] ![] ↔ ¬ b.rejects q) from
    this _ p (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro q h
    cases q with
    | rel r v => exact b.relation r v
    | nrel r v =>
      change (¬ b.Holds (.rel r v) ![] ![]) ↔ ¬ b.rejects (∼(.rel r v : P))
      rw [b.neg, b.relation]
    | fvar i t => exact b.member i t
    | nfvar i t =>
      change (¬ b.Holds (.fvar i t) ![] ![]) ↔ ¬ b.rejects (∼(.fvar i t : P))
      rw [b.neg, b.member]
    | bvar i | nbvar i => exact i.elim0
    | verum => exact iff_of_true trivial b.top
    | falsum =>
      change False ↔ ¬b.rejects (∼⊤)
      rw [b.neg]
      exact iff_of_false id (fun h => h b.top)
    | and p q =>
      change (b.Holds p ![] ![] ∧ b.Holds q ![] ![]) ↔ ¬ b.rejects (p ⋏ q)
      change max p.complexity q.complexity + 1 < k+1 at h
      rw [b.conj, not_or, ih p (by omega), ih q (by omega)]
    | or p q =>
      change (b.Holds p ![] ![] ∨ b.Holds q ![] ![]) ↔ ¬ b.rejects (p ⋎ q)
      change max p.complexity q.complexity + 1 < k+1 at h
      rw [b.disj, ih p (by omega), ih q (by omega)]
      tauto
    | all₁ p =>
      change (∀ t : T, b.Holds p ![] ![t]) ↔ ¬ b.rejects (∀¹ p)
      rw [b.all_num, not_exists]
      exact forall_congr' fun t => (b.number_instance p t).symm.trans
        (ih _ (by rw [FirstOrder.Rewriting.subst, depth_rew];exact Nat.lt_of_succ_lt_succ h))
    | exs₁ p =>
      change (∃ t : T, b.Holds p ![] ![t]) ↔ ¬ b.rejects (∃¹ p)
      rw [b.ex_num, not_forall]
      exact exists_congr fun t => (b.number_instance p t).symm.trans
        (ih _ (by rw [FirstOrder.Rewriting.subst, depth_rew];exact Nat.lt_of_succ_lt_succ h))
    | all₂ p =>
      change (∀ X ∈ Set.range b.named, b.Holds p ![X] ![]) ↔ ¬ b.rejects (∀² p)
      rw [b.all_set, not_exists, Set.forall_mem_range]
      exact forall_congr' fun i => (b.set_instance p i).symm.trans
        (ih _ (by rw [depth_set];exact Nat.lt_of_succ_lt_succ h))
    | exs₂ p =>
      change (∃ X ∈ Set.range b.named, b.Holds p ![X] ![]) ↔ ¬ b.rejects (∃² p)
      rw [b.ex_set, not_forall, Set.exists_range_iff]
      exact exists_congr fun i => (b.set_instance p i).symm.trans
        (ih _ (by rw [depth_set];exact Nat.lt_of_succ_lt_succ h))

theorem sentence (p : SecondOrder.Sentence ℒₒᵣ) : b.world ⊧ p ↔ ¬ b.rejects (emb p) := by
  rw [← truth]
  have v {M : Type} [FirstOrder.Tarski.Structure ℒₒᵣ M] {U : Set (Set M)}
      (s : ℕ → Set M) (f : ℕ → M) :
      (emb p).Eval U s f ![] ![] ↔ p.Eval U Empty.elim Empty.elim ![] ![] := by
    change (SecondOrder.Rew.emb.app (FirstOrder.Rewriting.emb p) : P).Eval U s f ![] ![] ↔ _
    rw [eval_app, eval_rew]
    exact iff_of_eq (by congr! 3)
  exact (v (M := b.world.Dom) (U := b.world.sets) b.named Semiterm.fvar).symm

end Branch

abbrev Raw := SecondOrder.Tarski.Struc.{0, 0} ℒₒᵣ

theorem raw_counter {p : SecondOrder.Sentence ℒₒᵣ} (h : ¬ Deduction.rca₀Calculus ⊢ p) :
    ∃ s : Raw, s.sets.Nonempty ∧ s ⊧* Deduction.rca₀ ∧ ¬ (s ⊧ p) := by
  obtain ⟨b, hb⟩ := extend (start h)
  refine ⟨b.world, ⟨_, 0, rfl⟩, ?_, fun e => (b.sentence p).mp e hb⟩
  exact Semantics.modelsSet_iff.mpr fun {σ} hσ => (b.sentence σ).mpr (b.closed σ hσ)

end ReverseMath.Monitor.Restricted
