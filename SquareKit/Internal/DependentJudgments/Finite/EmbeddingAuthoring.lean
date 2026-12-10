import SquareKit.Internal.DependentJudgments.Proposition.Embedding
import SquareKit.Internal.DependentJudgments.Finite.Normalization
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Embedding.Encoding
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace P
open Proposition
variable {V W : Type} (σ : V → Proposition.Expression W)
private theorem subst_sigma (a b : Proposition.Expression V) :
    (Syntax.sigma a b).subst σ = Syntax.sigma (a.subst σ) (b.subst σ) := by
  change FinitaryTerm.node _ _ = FinitaryTerm.node _ _
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem subst_contraction (Γ A : Proposition.Expression V) :
    (Contractibility.contraction Γ A).subst σ =
      Contractibility.contraction (Γ.subst σ) (A.subst σ) := by
  simp only [Contractibility.contraction, Syntax.body, Syntax.duplicate,
    Syntax.subst_pi, Syntax.subst_identity, Syntax.subst_subTy, Syntax.subst_weaken,
    Syntax.subst_extend, Syntax.subst_subTm, Syntax.subst_generic]
private theorem subst_contr (Γ A : Proposition.Expression V) :
    (Contractibility.isContr Γ A).subst σ = Contractibility.isContr (Γ.subst σ) (A.subst σ) := by
  simp only [Contractibility.isContr, subst_sigma, subst_contraction]
private theorem subst_graph (Γ A C e : Proposition.Expression V) :
    (Embedding.graph Γ A C e).subst σ =
      Embedding.graph (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  unfold Embedding.graph
  rw [Term.subst_comp]
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem subst_pathAction (Γ A C e : Proposition.Expression V) :
    (Embedding.pathAction Γ A C e).subst σ =
      Embedding.pathAction (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  unfold Embedding.pathAction
  rw [Term.subst_comp]
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem subst_image (Γ A C e : Proposition.Expression V) :
    (Embedding.imageRelation Γ A C e).subst σ =
      Embedding.imageRelation (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  unfold Embedding.imageRelation
  rw [Term.subst_comp]
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem subst_equiv (Γ A C e : Proposition.Expression V) :
    (Embedding.isEquiv Γ A C e).subst σ =
      Embedding.isEquiv (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  simp only [Embedding.isEquiv, Syntax.subst_pi, subst_contr, Syntax.subst_extend, subst_graph]
private theorem subst_embedding (Γ A C e : Proposition.Expression V) :
    (Embedding.isEmbedding Γ A C e).subst σ =
      Embedding.isEmbedding (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  simp only [Embedding.isEmbedding, Embedding.isEquiv, Syntax.subst_pi, subst_contr, subst_graph, subst_image, subst_pathAction,
    Syntax.pairwiseContext, Syntax.body, Syntax.duplicate,
    Syntax.subst_identity, Syntax.subst_subTy, Syntax.subst_weaken, Syntax.subst_extend,
    Syntax.subst_subTm, Syntax.subst_generic]
end P

private abbrev liftExpression {W : Type} (t : Proposition.Expression W) : Finite.Expression W :=
  ((t.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature

private theorem lift_subst {V W : Type} (e : Proposition.Expression V) (σ : V → Proposition.Expression W) :
    liftExpression (e.subst σ) = (liftExpression e).subst (fun i => liftExpression (σ i)) := by
  simp only [liftExpression, Term.inl_subst]

variable {V : Type} (Γ A C e t : Finite.Expression V)
private abbrev rename4 : Fin 4 → Proposition.Expression (Fin 5) := fun i => .var i.castSucc

private theorem embedding_lift_arity :
    (liftExpression (Proposition.Embedding.isEmbedding (.var 0 : Proposition.Expression (Fin 5)) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e,t] =
    (liftExpression (Proposition.Embedding.isEmbedding (.var 0 : Proposition.Expression (Fin 4)) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e] := by
  have rename := P.subst_embedding rename4 (.var 0) (.var 1) (.var 2) (.var 3)
  change ((Proposition.Embedding.isEmbedding (.var 0 : Proposition.Expression (Fin 4)) (.var 1) (.var 2) (.var 3)).subst rename4) = (Proposition.Embedding.isEmbedding (.var 0 : Proposition.Expression (Fin 5)) (.var 1) (.var 2) (.var 3)) at rename
  rw [← rename, lift_subst, Term.subst_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

end SquareKit.Internal.DependentJudgments.Finite.Embedding.Encoding


/-! The finite interface retains the generic contractible-path-fiber embedding contract. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Embedding
open GuardedTheory Finite.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A C e t : Expression V}

private abbrev liftExpression {W : Type} (t : Proposition.Expression W) : Expression W :=
  ((t.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private abbrev liftRule (r : Rule Proposition.signature) : Rule Finite.signature :=
  ((r.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private def fromProposition (r : Rule Proposition.signature)
    (d : Derivation Proposition.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Expression V)
    (hs : ∀ i, Derivation Fiber.theory Ω (((liftRule r).premise i).subst ρ)) :
    Derivation Fiber.theory Ω ((liftRule r).conclusion.subst ρ) := by
  have base : Derivation Finite.theory (List.ofFn (liftRule r).premise) (liftRule r).conclusion := by
    simpa only [liftRule, Rule.inl, List.map_ofFn, Function.comp_def] using
      (((d.inl IndexedBase.rule).inl LocalLogic.rule).inl Finite.rule)
  exact Derivation.instantiateRule (Finite.Reindexing.retain.transport base) ρ hs

abbrev isEmbedding (Γ A C e : Expression V) :=
  (liftExpression (Proposition.Embedding.isEmbedding (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e]
abbrev injection (Γ A C e t : Expression V) :=
  (liftExpression (Proposition.Embedding.injection (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))).subst ![Γ,A,C,e,t]

local macro "normalizeEmbeddingSyntax" : tactic =>
  `(tactic| (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))))

private abbrev mapPremises : Fin 3 → Proposition.Judgment (Fin 4) :=
  ![Proposition.Syntax.family (.var 0) (.var 1), Proposition.Syntax.family (.var 0) (.var 2),
    Proposition.Syntax.term (Proposition.Syntax.extend (.var 0) (.var 1))
      (Proposition.Syntax.subTy (.var 2) (Proposition.Syntax.weaken (.var 0) (.var 1))) (.var 3)]

def isEmbeddingType (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Fiber.extend Γ A) (Fiber.subTy C (Fiber.weaken Γ A)) e) :
    Ty (Ω := Ω) Γ (isEmbedding Γ A C e) := by
  let r : Rule Proposition.signature := {
    parameterCount := 4, hypotheses := 3, premise := mapPremises,
    conclusion := Proposition.Syntax.family (.var 0)
      (Proposition.Embedding.isEmbedding (.var 0) (.var 1) (.var 2) (.var 3)) }
  have d : Derivation Proposition.theory (List.ofFn r.premise) r.conclusion :=
    Proposition.Embedding.isEmbeddingType (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩))
  have out := fromProposition (Ω := Ω) r d ![Γ,A,C,e]
    (Fin.cases (by convert hA using 1; normalizeEmbeddingSyntax)
      (Fin.cases (by convert hC using 1; normalizeEmbeddingSyntax)
        (Fin.cases (by convert he using 1; normalizeEmbeddingSyntax) (fun i => nomatch i))))
  convert out using 1
  normalizeEmbeddingSyntax

set_option maxHeartbeats 400000 in
def toInjectivityTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Fiber.extend Γ A) (Fiber.subTy C (Fiber.weaken Γ A)) e)
    (ht : Tm (Ω := Ω) Γ (isEmbedding Γ A C e) t) :
    Tm (Ω := Ω) (injectivityContext Γ A C e) (injectivityBody Γ A C e) (injection Γ A C e t) := by
  let r : Rule Proposition.signature := {
    parameterCount := 5, hypotheses := 4,
    premise := ![Proposition.Syntax.family (.var 0) (.var 1), Proposition.Syntax.family (.var 0) (.var 2),
      Proposition.Syntax.term (Proposition.Syntax.extend (.var 0) (.var 1))
        (Proposition.Syntax.subTy (.var 2) (Proposition.Syntax.weaken (.var 0) (.var 1))) (.var 3),
      Proposition.Syntax.term (.var 0) (Proposition.Embedding.isEmbedding (.var 0) (.var 1) (.var 2) (.var 3)) (.var 4)],
    conclusion := Proposition.Syntax.term
      (Proposition.Syntax.extend (Proposition.Syntax.pairwiseContext (.var 0) (.var 1))
        (Proposition.Embedding.imageRelation (.var 0) (.var 1) (.var 2) (.var 3)))
      (Proposition.Syntax.subTy (Proposition.Syntax.body (.var 0) (.var 1))
        (Proposition.Syntax.weaken (Proposition.Syntax.pairwiseContext (.var 0) (.var 1))
          (Proposition.Embedding.imageRelation (.var 0) (.var 1) (.var 2) (.var 3))))
      (Proposition.Embedding.injection (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) }
  have d : Derivation Proposition.theory (List.ofFn r.premise) r.conclusion :=
    Proposition.Embedding.toInjectivityTyped (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨3,rfl⟩))
  have out := fromProposition (Ω := Ω) r d ![Γ,A,C,e,t]
    (Fin.cases (by convert hA using 1; normalizeEmbeddingSyntax)
      (Fin.cases (by convert hC using 1; normalizeEmbeddingSyntax)
        (Fin.cases (by convert he using 1; normalizeEmbeddingSyntax)
          (Fin.cases (by
            convert ht using 1
            change Atom.pred _ _ = Atom.pred _ _
            congr 1
            funext j
            fin_cases j
            · rfl
            · exact Encoding.embedding_lift_arity Γ A C e t
            · rfl) (fun i => nomatch i)))))
  convert out using 1
  normalizeEmbeddingSyntax

end SquareKit.Internal.DependentJudgments.Finite.Embedding
