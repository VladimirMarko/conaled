import SquareKit.Internal.DependentJudgments.Finite.EmbeddingGeneric
import SquareKit.Internal.DependentJudgments.Finite.EmbeddingAuthoring
import SquareKit.Internal.DependentJudgments.Proposition.EmbeddingFibers

/-! Finite injectivity supplies the original contractible-path-fiber embedding data. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Embedding.Converse.Encoding
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace P
open Proposition
variable {V W : Type} (σ : V → Proposition.Expression W)
private theorem subst_sigma (a b : Proposition.Expression V) :
    (Proposition.Syntax.sigma a b).subst σ = Proposition.Syntax.sigma (a.subst σ) (b.subst σ) := by
  change FinitaryTerm.node _ _ = FinitaryTerm.node _ _
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem subst_contraction (Γ A : Proposition.Expression V) :
    (Proposition.Contractibility.contraction Γ A).subst σ =
      Proposition.Contractibility.contraction (Γ.subst σ) (A.subst σ) := by
  simp only [Proposition.Contractibility.contraction, Proposition.Syntax.body, Proposition.Syntax.duplicate,
    Proposition.Syntax.subst_pi, Proposition.Syntax.subst_identity, Proposition.Syntax.subst_subTy, Proposition.Syntax.subst_weaken,
    Proposition.Syntax.subst_extend, Proposition.Syntax.subst_subTm, Proposition.Syntax.subst_generic]
private theorem subst_contr (Γ A : Proposition.Expression V) :
    (Proposition.Contractibility.isContr Γ A).subst σ = Proposition.Contractibility.isContr (Γ.subst σ) (A.subst σ) := by
  simp only [Proposition.Contractibility.isContr, subst_sigma, subst_contraction]
private theorem subst_graph (Γ A C e : Proposition.Expression V) :
    (Proposition.Embedding.graph Γ A C e).subst σ =
      Proposition.Embedding.graph (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  unfold Proposition.Embedding.graph
  rw [Term.subst_comp]
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem subst_pathAction (Γ A C e : Proposition.Expression V) :
    (Proposition.Embedding.pathAction Γ A C e).subst σ =
      Proposition.Embedding.pathAction (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  unfold Proposition.Embedding.pathAction
  rw [Term.subst_comp]
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem subst_image (Γ A C e : Proposition.Expression V) :
    (Proposition.Embedding.imageRelation Γ A C e).subst σ =
      Proposition.Embedding.imageRelation (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  unfold Proposition.Embedding.imageRelation
  rw [Term.subst_comp]
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem subst_equiv (Γ A C e : Proposition.Expression V) :
    (Proposition.Embedding.isEquiv Γ A C e).subst σ =
      Proposition.Embedding.isEquiv (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  simp only [Proposition.Embedding.isEquiv, Proposition.Syntax.subst_pi, subst_contr, Proposition.Syntax.subst_extend, subst_graph]
private theorem subst_embedding (Γ A C e : Proposition.Expression V) :
    (Proposition.Embedding.isEmbedding Γ A C e).subst σ =
      Proposition.Embedding.isEmbedding (Γ.subst σ) (A.subst σ) (C.subst σ) (e.subst σ) := by
  simp only [Proposition.Embedding.isEmbedding, Proposition.Embedding.isEquiv, Proposition.Syntax.subst_pi, subst_contr, subst_graph, subst_image, subst_pathAction,
    Proposition.Syntax.pairwiseContext, Proposition.Syntax.body, Proposition.Syntax.duplicate,
    Proposition.Syntax.subst_identity, Proposition.Syntax.subst_subTy, Proposition.Syntax.subst_weaken, Proposition.Syntax.subst_extend,
    Proposition.Syntax.subst_subTm, Proposition.Syntax.subst_generic]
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

end SquareKit.Internal.DependentJudgments.Finite.Embedding.Converse.Encoding
namespace SquareKit.Internal.DependentJudgments.Finite.Embedding.Converse
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory Finite.Fiber
open SquareKit.Internal.DependentJudgments.Finite.Embedding.Generic.F
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Finite.Judgment V)} {Γ A C e t n d : Finite.Expression V}
private abbrev liftP {W : Type} (q : Proposition.Expression W) : Finite.Expression W :=
  ((q.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private abbrev liftS := @Finite.FiberPathProposition.liftExpr
private abbrev liftR (r : Rule Proposition.signature) : Rule Finite.signature :=
  ((r.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
namespace Template
open Proposition.Embedding
private abbrev prem : Fin 4 → Proposition.Judgment (Fin 5) :=
  ![Proposition.Syntax.family (.var 0) (.var 1), Proposition.Syntax.family (.var 0) (.var 2),
    Proposition.Syntax.term (Proposition.Syntax.extend (.var 0) (.var 1))
      (Proposition.Syntax.subTy (.var 2) (Proposition.Syntax.weaken (.var 0) (.var 1))) (.var 3),
    Proposition.Syntax.term (Fibers.base (.var 0) (.var 1) (.var 2) (.var 3))
      (Proposition.Contractibility.isContr (Fibers.base (.var 0) (.var 1) (.var 2) (.var 3))
        (Stable.target (.var 0) (.var 1) (.var 2) (.var 3))) (.var 4)]
private def r : Rule Proposition.signature := {
  parameterCount := 5, hypotheses := 4, premise := prem,
  conclusion := Proposition.Syntax.term (.var 0) (Proposition.Embedding.isEmbedding (.var 0) (.var 1) (.var 2) (.var 3))
    (Fibers.close (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) }
private def h (i : Fin 4) : Derivation Proposition.Reindexing.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
private def proof : Derivation Proposition.Reindexing.theory (List.ofFn r.premise) r.conclusion :=
  Stable.fromTargetContractibility (h 0) (h 1) (h 2) (h 3)
end Template
private def retained : Derivation Finite.Fiber.theory (List.ofFn (liftR Template.r).premise) (liftR Template.r).conclusion := by
  have d := Template.proof
  have l := LocalLogic.Reindexing.retainStableProposition.transport ((d.inl IndexedBase.rule).inl LocalLogic.rule)
  have f := Finite.Reindexing.retainStableLocalLogic.transport (l.inl Finite.rule)
  simpa only [liftR, Rule.inl, List.map_ofFn, Function.comp_def] using f
private abbrev liftAtom {W : Type} (q : Proposition.Judgment W) : Finite.Judgment W :=
  ((q.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
local macro "norm" : tactic =>
  `(tactic| (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))))
private theorem contractibility_lift {W : Type} (g a t : Proposition.Expression W) (ρ : W → Finite.Expression V) :
    (liftAtom (Proposition.Syntax.term g (Proposition.Contractibility.isContr g a) t)).subst ρ =
      Finite.Fiber.term ((liftP g).subst ρ) (Finite.FiberPathContractibility.isContr ((liftP g).subst ρ) ((liftP a).subst ρ)) ((liftP t).subst ρ) := by
  norm
private theorem base5 (Γ A C e t : Finite.Expression V) :
    (liftP (Proposition.Embedding.Fibers.base (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e,t] = H Γ A C e := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem target5 (Γ A C e t : Finite.Expression V) :
    (liftP (Proposition.Embedding.Stable.target (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e,t] = originalTarget Γ A C e := by
  unfold Proposition.Embedding.Stable.target
  simp only [liftP, Term.inl_subst, Term.subst_comp]
  change (liftS (Sigma.EmbeddingGraph.Original.target (.var 0) (.var 1) (.var 2) (.var 3))).subst _ =
    (liftS (Sigma.EmbeddingGraph.Original.target (.var 0) (.var 1) (.var 2) (.var 3))).subst _
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem input_eq (Γ A C e t : Finite.Expression V) :
    ((liftR Template.r).premise (3 : Fin 4)).subst ![Γ,A,C,e,t] =
      Finite.Fiber.term (H Γ A C e) (Finite.FiberPathContractibility.isContr (H Γ A C e) (originalTarget Γ A C e)) t := by
  have out := contractibility_lift (Proposition.Embedding.Fibers.base (.var 0) (.var 1) (.var 2) (.var 3))
    (Proposition.Embedding.Stable.target (.var 0) (.var 1) (.var 2) (.var 3)) (.var 4) ![Γ,A,C,e,t]
  rw [base5,target5] at out
  exact out
abbrev close (Γ A C e t : Finite.Expression V) :=
  (liftP (Proposition.Embedding.Fibers.close (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))).subst ![Γ,A,C,e,t]
private theorem output_eq (Γ A C e t : Finite.Expression V) :
    (liftR Template.r).conclusion.subst ![Γ,A,C,e,t] = Finite.Fiber.term Γ (Finite.Embedding.isEmbedding Γ A C e) (close Γ A C e t) := by
  change Atom.pred _ _ = Atom.pred _ _
  congr 1
  funext i
  fin_cases i
  · rfl
  · exact Encoding.embedding_lift_arity Γ A C e t
  · rfl

def closeTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy C (Finite.Fiber.weaken Γ A)) e)
    (ht : Tm (Ω := Ω) (H Γ A C e) (Finite.FiberPathContractibility.isContr (H Γ A C e) (originalTarget Γ A C e)) t) :
    Tm (Ω := Ω) Γ (Finite.Embedding.isEmbedding Γ A C e) (close Γ A C e t) := by
  have out := Derivation.instantiateRule (Ω := Ω) retained ![Γ,A,C,e,t]
    (Fin.cases (by convert hA using 1; norm) (Fin.cases (by convert hC using 1; norm)
      (Fin.cases (by convert he using 1; norm) (Fin.cases (by exact (input_eq Γ A C e t).symm ▸ ht) (fun i => nomatch i)))))
  rw [output_eq] at out
  exact out

def fromInjectivity (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hinj : Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e) (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    Σ t, Tm (Ω := Ω) Γ (Finite.Embedding.isEmbedding Γ A (Finite.Syntax.fiber n) e) t := by
  obtain ⟨t,ht⟩ := genericContractibility hA hn he hinj
  rw [← target_eq] at ht
  exact ⟨_,closeTyped hA (finiteType hn) he ht⟩
end SquareKit.Internal.DependentJudgments.Finite.Embedding.Converse
