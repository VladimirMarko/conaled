import Examples.NativeBitSplit

namespace SquareKit.NativeBit.Semantics.Split
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual
open Algebra (push)
open Elimination (S pack split instantiate)

variable (F : Family) {V : Type} {Γ : Context eliminationSignature V}
  {A : EExpr V} {B C : EExpr (Fin 1 ⊕ V)} {e : EExpr (Fin 2 ⊕ V)} {ρ : V → D}

theorem branch_fits (g : (model F).Fits Γ ρ) {p : D}
    (hp : Has p ((model F).eval ρ (S A B))) :
    (model F).Fits (branchContext Γ A B) (push (push ρ (first p)) (second p)) := by
  rw [eval_S] at hp
  exact (model F).extend ((model F).extend g (parts hp).1) (parts hp).2

theorem branch_has (g : (model F).Fits Γ ρ) {p : D}
    (hp : Has p ((model F).eval ρ (S A B)))
    (he : (model F).Valid (Judgment.term (branchContext Γ A B)
      (Expr.rename flattenToNested e) (branchType A B C))) :
    Has ((model F).eval (Sum.elim (unpack p) ρ) e) ((model F).eval (push ρ p) C) := by
  have h := he _ (branch_fits F g hp)
  change Has ((model F).eval _ (Expr.rename flattenToNested e))
    ((model F).eval _ (branchType A B C)) at h
  rw [eval_S] at hp
  rw [eval_nested, eval_motive, rebuild hp] at h
  exact h

theorem rules (r : EliminationRule) : (model F).Sound r.schema := by
  intro h
  cases r <;> simp only [EliminationRule.schema, EliminationRule.motiveBranch,
    EliminationRule.family, List.nil_append, List.cons_append, Algebra.Valid,
    Judgment.term, Judgment.type, Judgment.termEq, Algebra.Holds] at h ⊢ <;> intro ρ g
  case formation => trivial
  case pack Γ A B a b =>
    rw [eval_pack, eval_S]
    refine product_mk (B := fun x => (model F).eval (push ρ x) B)
      (y := (model F).eval ρ b) (h ⟨3, by simp⟩ ρ g) ?_
    have hb : Has ((model F).eval ρ b) ((model F).eval ρ (instantiate B a)) :=
      h ⟨4, by simp⟩ ρ g
    rw [Algebra.inst] at hb
    exact hb
  case split Γ A B C e p =>
    rw [eval_split, Algebra.inst]
    exact branch_has F (A := A) (B := B) g (h ⟨5, by simp⟩ ρ g) (h ⟨4, by simp⟩)
  case splitBeta Γ A B C e a b =>
    have ha : Has ((model F).eval ρ a) ((model F).eval ρ A) := h ⟨5, by simp⟩ ρ g
    have hb : Has ((model F).eval ρ b) ((model F).eval ρ (instantiate B a)) :=
      h ⟨6, by simp⟩ ρ g
    rw [Algebra.inst] at hb
    rw [eval_split, Algebra.inst, eval_pack, eval_branchAt]
    constructor
    · apply branch_has F (A := A) (B := B) g _ (h ⟨4, by simp⟩)
      rw [eval_S]
      exact product_mk ha hb
    · change (model F).eval (Sum.elim (slots (val (unbox ((model F).eval ρ a)))
        (val (unbox ((model F).eval ρ b)))) ρ) e = _
      rw [out ha, out hb]
  case eta Γ A B p =>
    have hp : Has ((model F).eval ρ p) ((model F).eval ρ (S A B)) := h ⟨3, by simp⟩ ρ g
    rw [eval_S] at hp
    rw [eval_S, eval_pack, Elimination.first, Elimination.second, eval_split, eval_split]
    have eq := rebuild hp
    exact ⟨eq.symm ▸ hp, eq⟩

theorem congruences (r : EliminationCongruence) : (model F).Sound r.schema := by
  intro h
  cases r <;> simp only [EliminationCongruence.schema, EliminationCongruence.families,
    EliminationCongruence.endpoints, List.nil_append, List.cons_append, Algebra.Valid,
    Judgment.typeEq, Judgment.termEq, Algebra.Holds] at h ⊢ <;> intro ρ g
  case formation Γ A A' B B' =>
    rw [eval_S, eval_S]
    refine ⟨trivial, product_eq (h ⟨5, by simp⟩ ρ g).2 ?_⟩
    intro x hx
    exact (h ⟨6, by simp⟩ _ ((model F).extend (A := A) g hx)).2
  case pack =>
    refine ⟨h ⟨9, by simp⟩ ρ g, ?_⟩
    rw [eval_pack, eval_pack]
    exact congrArg₂ mk (h ⟨7, by simp⟩ ρ g).2 (h ⟨8, by simp⟩ ρ g).2
  case split Γ A A' B B' C C' e e' p p' =>
    refine ⟨h ⟨14, by simp⟩ ρ g, ?_⟩
    have hp : Has ((model F).eval ρ p) ((model F).eval ρ (S A B)) ∧
        (model F).eval ρ p = (model F).eval ρ p' := h ⟨13, by simp⟩ ρ g
    have he := (h ⟨12, by simp⟩ _ (branch_fits F g hp.1)).2
    change (model F).eval _ (Expr.rename flattenToNested e) =
      (model F).eval _ (Expr.rename flattenToNested e') at he
    rw [eval_nested, eval_nested] at he
    rw [eval_split, eval_split, ← hp.2]
    exact he

end SquareKit.NativeBit.Semantics.Split
