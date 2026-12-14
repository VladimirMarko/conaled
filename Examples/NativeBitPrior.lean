import Examples.NativeBitValues

/-! Soundness of the entire old projection theory with declarations
and congruences. This presentation Has no eta rule. -/
namespace SquareKit.NativeBit.Semantics
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual
open Projection
open Algebra (push)

variable (F : Family)

theorem recover {x A : D} (h : Has x A) : Has (val (unbox x)) A ∧ val (unbox x) = x := by
  rw [out h]
  exact ⟨h, rfl⟩

theorem projectionRule_sound (r : ProjectionRule false) : (prior F).Sound r.schema := by
  intro h
  cases r <;> simp only [ProjectionRule.schema, ProjectionRule.components,
    ProjectionRule.argument, ProjectionRule.family, List.nil_append,
    List.cons_append, Algebra.Valid, Judgment.term, Judgment.type, Judgment.termEq,
    Algebra.Holds] at h ⊢ <;> intro ρ g
  case formation => trivial
  case pair Γ A B a b =>
    rw [eval_pair, eval_P]
    refine product_mk (B := fun x => (prior F).eval (push ρ x) B)
      (y := (prior F).eval ρ b) (h ⟨3, by simp⟩ ρ g) ?_
    have hb : Has ((prior F).eval ρ b) ((prior F).eval ρ (Elimination.instantiate B a)) :=
      h ⟨4, by simp⟩ ρ g
    rw [Algebra.inst] at hb
    exact hb
  case first Γ A B p =>
    have hp : Has ((prior F).eval ρ p) ((prior F).eval ρ (P A B)) := h ⟨3, by simp⟩ ρ g
    rw [eval_P] at hp
    rw [eval_fst]
    exact (parts hp).1
  case second Γ A B p =>
    have hp : Has ((prior F).eval ρ p) ((prior F).eval ρ (P A B)) := h ⟨3, by simp⟩ ρ g
    rw [eval_P] at hp
    rw [eval_snd, Algebra.inst, eval_fst]
    exact (parts hp).2
  case firstBeta =>
    rw [eval_fst, eval_pair]
    have p := h ⟨3, by simp⟩ ρ g
    exact recover p
  case secondBeta =>
    rw [eval_snd, eval_pair]
    have p := h ⟨4, by simp⟩ ρ g
    exact recover p
  case eta h => contradiction

theorem projectionCongruence_sound (r : ProjectionCongruence) : (prior F).Sound r.schema := by
  intro h
  cases r <;> simp only [ProjectionCongruence.schema, ProjectionCongruence.families,
    ProjectionCongruence.endpoints, List.nil_append, List.cons_append, Algebra.Valid,
    Judgment.typeEq, Judgment.termEq, Algebra.Holds] at h ⊢ <;> intro ρ g
  case formation Γ A A' B B' =>
    rw [eval_P, eval_P]
    refine ⟨trivial, product_eq (h ⟨5, by simp⟩ ρ g).2 ?_⟩
    intro x hx
    exact (h ⟨6, by simp⟩ _ ((prior F).extend (A := A) g hx)).2
  case pair =>
    refine ⟨h ⟨9, by simp⟩ ρ g, ?_⟩
    rw [eval_pair, eval_pair]
    exact congrArg₂ mk (h ⟨7, by simp⟩ ρ g).2 (h ⟨8, by simp⟩ ρ g).2
  case first =>
    refine ⟨h ⟨8, by simp⟩ ρ g, ?_⟩
    rw [eval_fst, eval_fst]
    exact congrArg first (h ⟨7, by simp⟩ ρ g).2
  case second =>
    refine ⟨h ⟨8, by simp⟩ ρ g, ?_⟩
    rw [eval_snd, eval_snd]
    exact congrArg second (h ⟨7, by simp⟩ ρ g).2

open DependentPairDeclarations (projection)
open DependentPairDeclarations.Projection (B s t d)

theorem eval_B (ρ : V → D) (n : PExpr V) :
    (prior F).eval ρ (B n) = F.fiber ((prior F).eval ρ n) :=
  congrArg F.fiber (eval_zero F ρ n)

theorem eval_s (ρ : V → D) (m : PExpr V) :
    (prior F).eval ρ (s m) = val (.number (F.step (num ((prior F).eval ρ m)))) :=
  congrArg (fun x => val (.number (F.step (num x)))) (eval_zero F ρ m)

theorem eval_d (ρ : V → D) (m : PExpr V) :
    (prior F).eval ρ (d m) = val (.number (F.other (num ((prior F).eval ρ m)))) :=
  congrArg (fun x => val (.number (F.other (num x)))) (eval_zero F ρ m)

theorem eval_t (ρ : V → D) (m : PExpr V) :
    (prior F).eval ρ (t m) = val (.number (F.next (num ((prior F).eval ρ m)))) :=
  congrArg (fun x => val (.number (F.next (num x)))) (eval_zero F ρ m)

theorem declarations (r : DependentPairDeclarations.Rule projectionSignature) :
    (prior F).Sound (r.schema projection) := by
  intro h
  cases r <;> simp only [DependentPairDeclarations.Rule.schema, Algebra.Valid,
    Judgment.term, Judgment.type] at * <;> intro ρ g
  case N | B | C => trivial
  case s | d | u => rfl
  case t Γ m =>
    change Has ((prior F).eval ρ (t m)) ((prior F).eval ρ (B (s m)))
    rw [eval_B, eval_s, eval_t]
    exact ⟨rfl, F.member _⟩

theorem congruences (r : DependentPairDeclarations.Congruence projectionSignature) :
    (prior F).Sound (r.schema projection) := by
  intro h
  cases r <;> simp only [DependentPairDeclarations.Congruence.schema, Algebra.Valid,
    Judgment.typeEq, Judgment.termEq, Algebra.Holds] at h ⊢ <;> intro ρ g
  case B =>
    refine ⟨trivial, ?_⟩
    rw [eval_B, eval_B]
    exact congrArg _ (h ⟨1, by simp⟩ ρ g).2
  case C => exact ⟨trivial, rfl⟩
  case u => exact ⟨rfl, rfl⟩
  case s =>
    refine ⟨rfl, ?_⟩
    rw [eval_s, eval_s, (h ⟨1, by simp⟩ ρ g).2]
  case d =>
    refine ⟨rfl, ?_⟩
    rw [eval_d, eval_d, (h ⟨1, by simp⟩ ρ g).2]
  case t =>
    rw [eval_B, eval_s, eval_t, eval_t]
    refine ⟨⟨rfl, F.member _⟩, ?_⟩
    rw [(h ⟨1, by simp⟩ ρ g).2]

theorem prior_valid {H : Judgment projectionSignature → Type}
    (holes : ∀ j, H j → (prior F).Valid j)
    {j} (d : Derivation (projectionPresentation false) H j) : (prior F).Valid j := by
  induction d with
  | hyp h => exact holes _ h
  | rule r ds ih =>
    rcases r with r | r | r | r | r
    · exact (prior F).structural r ih
    · exact projectionRule_sound F r ih
    · exact projectionCongruence_sound F r ih
    · exact declarations F r ih
    · exact congruences F r ih

end SquareKit.NativeBit.Semantics
