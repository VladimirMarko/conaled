import Scoped

/-! Only slots and literals are values. A test demands one. -/
namespace ScopedTrial
open Branches SquareKit.DependentTheoryMaps SquareKit.DependentPairJudgments.Contextual
variable {V W : Type}

abbrev Value (x : Tree V) := discipline.Fits True x
abbrev Program (x : Tree V) := discipline.Fits False x

theorem value_bit (b : Bool) : Value (bit b : Tree V) :=
  ⟨fun _ => ⟨b,rfl⟩,fun i => Fin.elim0 i⟩

theorem value_iff (x : Tree V) : Value x ↔ (∃ i, x = Expr.var i) ∨ ∃ b, x = bit b := by
  constructor
  · cases x with
    | var i => exact fun _ => .inl ⟨i,rfl⟩
    | app s a =>
      intro h
      obtain ⟨b,rfl⟩ := h.1 trivial
      exact .inr ⟨b,congrArg (Expr.app (S := sig) (V := V) (Op.bit b)) (funext fun i => Fin.elim0 i)⟩
  · rintro (⟨i,rfl⟩|⟨b,rfl⟩)
    · trivial
    · exact value_bit b

theorem program_alt {p q : Tree V} (h : Program p) (g : Program q) : Program (alt p q) := by
  refine ⟨False.elim,?_⟩
  intro i
  have e : discipline.requiresValue Op.alt i = False := by simp [discipline]
  rw [e]
  fin_cases i
  · exact h.rename _
  · exact g.rename _

theorem program_branch {x p q : Tree V} (a : Value x) (h : Program p) (g : Program q) :
    Program (branch x p q) := by
  refine ⟨False.elim,?_⟩
  intro i
  fin_cases i
  · exact (a.rename Sum.inr).relax
  · exact h.rename Sum.inr |>.weaken (by simp [discipline])
  · exact g.rename Sum.inr |>.weaken (by simp [discipline])

theorem program_seq {p : Tree V} {q : Tree (Fin 1 ⊕ V)} (h : Program p) (g : Program q) :
    Program (seq p q) := by
  refine ⟨False.elim,?_⟩
  intro i
  have e : discipline.requiresValue Op.seq i = False := by simp [discipline]
  rw [e]
  fin_cases i
  · exact h.rename _
  · exact g

theorem program_embed (p : P n) (f : Fin n → V) : Program (embed p f) := by
  induction p generalizing V with
  | read => trivial
  | pure b => exact (value_bit b).relax
  | fail | emit => exact ⟨False.elim,fun i => Fin.elim0 i⟩
  | alt p q ih jh => exact program_alt (ih f) (jh f)
  | branch i p q ih jh => exact program_branch (x := .var (f i)) trivial (ih f) (jh f)
  | seq p q ih jh =>
    exact program_seq (ih f) (jh (Fin.cases (.inl 0) (Sum.inr ∘ f)))

/-- Evaluate a well-sorted value. An admissible operation here can only be a literal. -/
def readValue (ρ : V → Bool) : (x : Tree V) → Value x → Bool
  | .var i, _ => ρ i
  | .app s _, h =>
    match s with
    | Op.bit b => b
    | .fail | .emit _ | .alt | .branch | .seq => by
      exfalso
      obtain ⟨b,e⟩ := h.1 trivial
      contradiction

theorem eval_value (event : Bool → List Bool) (ρ : V → Bool) (x : Tree V) (h : Value x) :
    eval event ρ x = single (readValue ρ x h) := by
  rcases (value_iff x).mp h with ⟨i,rfl⟩|⟨b,rfl⟩ <;> rfl

theorem simultaneous (event : Bool → List Bool) (ρ : W → Bool)
    (p : Tree V) (σ : V → Tree W) (h : discipline.Values σ) :
    eval event ρ (Expr.subst σ p) = eval event (fun i => readValue ρ (σ i) (h i)) p := by
  unfold eval
  rw [Algebra.subst]
  congr 1
  funext i
  exact eval_value event ρ _ (h i)

theorem embedded (event : Bool → List Bool) (ρ : W → Bool)
    (p : P n) (σ : Fin n → Tree W) (h : discipline.Values σ) :
    Program (Expr.subst σ (embed p id)) ∧
    eval event ρ (Expr.subst σ (embed p id)) =
      run event p (fun i => readValue ρ (σ i) (h i)) := by
  refine ⟨(program_embed p id).subst h,?_⟩
  rw [simultaneous _ _ _ _ h, agrees]
  rfl

/-- A single test of each slot forces the value restriction for all programs. -/
theorem values_iff (σ : V → Tree W) :
    discipline.Values σ ↔ ∀ p : Tree V, Program p → Program (Expr.subst σ p) := by
  refine ⟨fun h _ hp => hp.subst h,?_⟩
  intro h i
  have test := h (branch (.var i) (bit false) (bit true))
    (program_branch trivial (value_bit false).relax (value_bit true).relax)
  have arg := test.2 ⟨0, by decide⟩
  have val : Value (Expr.rename (Sum.inr : W → Fin 0 ⊕ W) (σ i)) :=
    arg.weaken (fun _ => ⟨rfl,rfl⟩)
  have back := val.rename (Sum.elim Fin.elim0 id)
  exact (SquareKit.DependentPairPresentations.unzero_zero (σ i)) ▸ back

end ScopedTrial
