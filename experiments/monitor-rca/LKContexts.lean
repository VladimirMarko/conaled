import ReverseMath.Deduction.Calculus

/-! One bounded proof and the finite consistency test. A sequent lists formulas
we intend to falsify. Instantiation ranges over both sorts of free names. -/

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

def memberSentence : SecondOrder.Sentence ℒₒᵣ :=
  ∃² (SecondOrder.Semiformula.bvar 0 Deduction.zeroTerm)

/-- A proof object with empty axiom multiset and witness ⊤. -/
def memberProof : TheoryRestrictedComprehension.Proof Deduction.rca₀Calculus memberSentence where
  axioms := 0
  axioms_mem := by simp
  derivation := by
    change {d : SecondOrder.LK.Derivation _ // d.RestrictedComprehension Deduction.rca₀Calculus.comprehension}
    let ψ : SecondOrder.Semiproposition ℒₒᵣ 0 1 := ⊤
    let φ : SecondOrder.Semiproposition ℒₒᵣ 1 0 := SecondOrder.Semiformula.bvar 0 Deduction.zeroTerm
    have e : (φ/⟦ψ⟧) = ⊤ := by simp [φ, ψ]
    have h : Deduction.rca₀Calculus.comprehension ψ := by
      change (𝚺⁰ 0).Mem ψ
      simp [ψ, FormulaClass.Mem]
      exact .bounded _ _ .verum
    have m : (⦃memberSentence⦄ + ∼(0 : Multiset (SecondOrder.Sentence ℒₒᵣ))).map
        (SecondOrder.Rew.emb.app.comp FirstOrder.Rewriting.emb) =
        (0 + ⦃∃² φ⦄ : SecondOrder.LK.Sequent ℒₒᵣ) := by
      simp [memberSentence, Multiset.tilde_def, φ, Deduction.zeroTerm]
    rw [m]
    let j : SecondOrder.LK.DerivationRestrictedComprehension Deduction.rca₀Calculus.comprehension
        (0 + ⦃φ/⟦ψ⟧⦄) := by
      rw [e, zero_add]
      exact ⟨.verum, .verum⟩
    exact ⟨.exs₂ (Γ := 0) (φ := φ) (ψ := ψ) j.val, .exs₂ j.property h⟩
end ReverseMath.Monitor.Restricted

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

abbrev F := SecondOrder.Semiproposition ℒₒᵣ
abbrev P := F 0 0
abbrev Q := SecondOrder.LK.Sequent ℒₒᵣ
abbrev A := Multiset (SecondOrder.Sentence ℒₒᵣ)
abbrev D := SecondOrder.LK.DerivationRestrictedComprehension Deduction.rca₀Calculus.comprehension

local instance : Structural D where
  weakening d := ⟨.weakening d.val, .weakening d.property⟩
  contraction d := ⟨.contraction d.val, .contraction d.property⟩

lemma traverse (Γ : Q) : Nonempty Γ.Traversal := by
  induction Γ using Multiset.induction_on with
  | empty => exact ⟨.zero⟩
  | cons φ Γ ih =>
    rw [← Multiset.add_atom_eq_cons]
    exact ⟨ih.some.succ φ⟩

def liftNames {N n : ℕ} (s f : ℕ → ℕ) (φ : F N n) : F N n :=
  (SecondOrder.Rew.rewrite s).app (FirstOrder.Rew.rewriteMap f ▹ φ)

abbrev emb : SecondOrder.Sentence ℒₒᵣ → P :=
  SecondOrder.Rew.emb.app.comp FirstOrder.Rewriting.emb

/-- For every pair of renamings there is a finite axiom multiset and a restricted
derivation. The multiset may depend on the renamings. No transformation of
derivation trees under substitution is assumed. -/
def Refuted (Γ : Q) : Prop :=
  ∀ s f : ℕ → ℕ, ∃ a : A, (∀ x ∈ a, x ∈ Deduction.rca₀Calculus.theory) ∧
    Nonempty (D (Γ.map (liftNames s f) + (∼a).map emb))

variable {Γ Δ : Q} {φ : P}

theorem Refuted.mono (h : Refuted Γ) (e : Γ ⊆ Δ) : Refuted Δ := by
  intro s f
  obtain ⟨a, ha, ⟨d⟩⟩ := h s f
  refine ⟨a, ha, ⟨Structural.ofSubset (traverse _).some (traverse _).some d ?_⟩⟩
  intro p hp
  rcases Multiset.mem_add.mp hp with l | r
  · obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp l
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨v, e hv, rfl⟩))
  · exact Multiset.mem_add.mpr (.inr r)

/-- If both alternatives had derivations, cut them at the same assignment. -/
theorem decide_name (h : ¬ Refuted Γ) (p : P) :
    ¬ Refuted (Γ + ⦃p⦄) ∨ ¬ Refuted (Γ + ⦃∼p⦄) := by
  by_contra! bad
  apply h
  intro s f
  obtain ⟨a, ha, ⟨d⟩⟩ := bad.1 s f
  obtain ⟨b, hb, ⟨e⟩⟩ := bad.2 s f
  refine ⟨a+b, fun x hx => (Multiset.mem_add.mp hx).elim (ha x) (hb x), ?_⟩
  have t : liftNames s f (∼p) = ∼liftNames s f p := by simp [liftNames]
  rw [Multiset.map_add, Multiset.map_atom, add_right_comm] at d
  rw [Multiset.map_add, Multiset.map_atom, t, add_right_comm] at e
  let u : D (_ + _) := ⟨.cut d.val e.val, .cut d.property e.property⟩
  rw [Multiset.tilde_add, Multiset.map_add]
  refine ⟨Structural.ofSubset (traverse _).some (traverse _).some u ?_⟩
  intro x hx
  simp only [Multiset.mem_add] at hx ⊢
  tauto

end ReverseMath.Monitor.Restricted

namespace ReverseMath.Monitor.Restricted
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder
variable {N n k : ℕ} (s f : ℕ → ℕ)

theorem commute {α : Type} {s : α → ℕ} (w : FirstOrder.SyntacticRew ℒₒᵣ n k) (p : SecondOrder.Semiformula ℒₒᵣ α ℕ N n) :
    w ▹ ((SecondOrder.Rew.rewrite s).app p) = (SecondOrder.Rew.rewrite s).app (w ▹ p) := by
  induction p using SecondOrder.Semiformula.rec' generalizing k <;>
    simp [*, SecondOrder.Semiformula.rew_rel, SecondOrder.Semiformula.rew_nrel]

theorem lift_num (p : F N n) :
    (liftNames s f p).shift₀ = liftNames s (Nat.succ ∘ f) p := by
  unfold liftNames SecondOrder.Semiproposition.shift₀ FirstOrder.Rewriting.shift
  rw [commute, ← FirstOrder.TransitiveRewriting.comp_app]
  congr 3
  ext i <;> simp [FirstOrder.Rew.comp_app]

theorem lift_set (p : F N n) :
    (liftNames s f p).shift₁ = liftNames (Nat.succ ∘ s) f p := by
  unfold liftNames SecondOrder.Semiproposition.shift₁
  rw [← SecondOrder.Rew.app_comp]
  congr 1

theorem lift_emb (p : SecondOrder.Sentence ℒₒᵣ) :
    liftNames s f (emb p) = emb p := by
  unfold liftNames emb
  change (SecondOrder.Rew.rewrite s).app (FirstOrder.Rew.rewriteMap f ▹ (SecondOrder.Rew.emb.app (FirstOrder.Rewriting.emb p))) = SecondOrder.Rew.emb.app (FirstOrder.Rewriting.emb p)
  unfold SecondOrder.Rew.emb FirstOrder.Rewriting.emb
  rw [commute, ← FirstOrder.TransitiveRewriting.comp_app, ← SecondOrder.Rew.app_comp]
  congr 3
  all_goals ext i <;> exact nomatch i

theorem fixed_num (p : SecondOrder.Sentence ℒₒᵣ) :
    (emb p).shift₀ = emb p := by
  simpa only [lift_emb] using lift_num id id (emb p)

theorem fixed_set (p : SecondOrder.Sentence ℒₒᵣ) :
    (emb p).shift₁ = emb p := by
  simpa only [lift_emb] using lift_set id id (emb p)

theorem start {p : SecondOrder.Sentence ℒₒᵣ} (h : ¬ Deduction.rca₀Calculus ⊢ p) :
    ¬ Refuted ⦃emb p⦄ := by
  intro w
  obtain ⟨a, ha, ⟨d⟩⟩ := w id id
  apply h
  refine ⟨⟨a, ha, ?_⟩⟩
  change D ((⦃p⦄ + ∼a).map emb)
  rw [Multiset.map_add, Multiset.map_atom]
  rw [Multiset.map_atom, lift_emb] at d
  exact d

end ReverseMath.Monitor.Restricted
