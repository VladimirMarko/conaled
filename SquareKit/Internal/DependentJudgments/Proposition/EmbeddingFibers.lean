import SquareKit.Internal.DependentJudgments.Proposition.Embedding
import SquareKit.Internal.DependentJudgments.Proposition.Reindexing
import SquareKit.Internal.DependentJudgments.Sigma.EmbeddingGraph

/-! Packaging uniform contractibility of path-action fibers into an embedding. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition.Embedding
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Fibers
open Proposition Proposition.Syntax Proposition.Pairwise Proposition.Embedding
variable {V : Type} {Ω : List (Proposition.Judgment V)}
variable {Γ A C e t f : Proposition.Expression V}
abbrev base (Γ A C e : Proposition.Expression V) :=
  Syntax.extend (Syntax.pairwiseContext Γ A) (imageRelation Γ A C e)
abbrev fiber (Γ A C e : Proposition.Expression V) :=
  graph (Syntax.pairwiseContext Γ A) (Syntax.body Γ A) (imageRelation Γ A C e) (pathAction Γ A C e)
abbrev input (Γ A C e : Proposition.Expression V) := Contractibility.isContr (base Γ A C e) (fiber Γ A C e)
abbrev middle (Γ A C e : Proposition.Expression V) := Syntax.pi (Syntax.duplicate Γ A)
  (isEquiv (Syntax.pairwiseContext Γ A) (Syntax.body Γ A) (imageRelation Γ A C e) (pathAction Γ A C e))
abbrev close (Γ A C e t : Proposition.Expression V) :=
  Syntax.lam A (middle Γ A C e)
    (Syntax.lam (Syntax.duplicate Γ A)
      (isEquiv (Syntax.pairwiseContext Γ A) (Syntax.body Γ A) (imageRelation Γ A C e) (pathAction Γ A C e))
      (Syntax.lam (imageRelation Γ A C e) (input Γ A C e) t))
abbrev openData (Γ A C e f : Proposition.Expression V) :=
  Syntax.unlam (imageRelation Γ A C e) (input Γ A C e) (openEmbedding Γ A C e f)
variable (hA : Pairwise.Ty (Ω := Ω) Γ A) (hC : Pairwise.Ty (Ω := Ω) Γ C)
  (he : Pairwise.Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e)
def inputType : Pairwise.Ty (Ω := Ω) (base Γ A C e) (input Γ A C e) :=
  Contractibility.isContrType (graphType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he))
def closeTyped (ht : Pairwise.Tm (Ω := Ω) (base Γ A C e) (input Γ A C e) t) :
    Pairwise.Tm (Ω := Ω) Γ (isEmbedding Γ A C e) (close Γ A C e t) :=
  Tm.lam hA (hA.duplicate.pi (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he)))
    (Tm.lam hA.duplicate (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he))
      (Tm.lam (imageType hA hC he) (inputType hA hC he) ht))
def openTyped (hf : Pairwise.Tm (Ω := Ω) Γ (isEmbedding Γ A C e) f) :
    Pairwise.Tm (Ω := Ω) (base Γ A C e) (input Γ A C e) (Fibers.openData Γ A C e f) :=
  Tm.unlam (imageType hA hC he) (inputType hA hC he)
    (Tm.unlam hA.duplicate (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he))
      (Tm.unlam hA (hA.duplicate.pi (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he))) hf))
def openClose (ht : Pairwise.Tm (Ω := Ω) (base Γ A C e) (input Γ A C e) t) :
    Pairwise.Equal (Ω := Ω) (Fibers.openData Γ A C e (close Γ A C e t)) t :=
  (Equal.unlam (Equal.unlam (Tm.beta hA
    (hA.duplicate.pi (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he)))
    (Tm.lam hA.duplicate (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he))
      (Tm.lam (imageType hA hC he) (inputType hA hC he) ht))))).transitive
    ((Equal.unlam (Tm.beta hA.duplicate (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he))
      (Tm.lam (imageType hA hC he) (inputType hA hC he) ht))).transitive
        (Tm.beta (imageType hA hC he) (inputType hA hC he) ht))
end Fibers

namespace Graph
abbrev liftExpr {V : Type} (q : Sigma.Expression V) : Proposition.Expression V :=
  (((q.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
abbrev sourceGraph {V : Type} (Γ A C e : Sigma.Expression V) :=
  Sigma.InjectiveFiber.fiber (Sigma.extend Γ C) (Sigma.subTy A (Sigma.weaken Γ C)) (Sigma.subTy C (Sigma.weaken Γ C))
    (Sigma.subTm e (Sigma.lift (Sigma.extend Γ C) A (Sigma.weaken Γ C))) (Sigma.generic Γ C)
private theorem subst_identity {V W : Type} (a x y : Sigma.Expression V) (σ : V → Sigma.Expression W) :
    (Sigma.identity a x y).subst σ = Sigma.identity (a.subst σ) (x.subst σ) (y.subst σ) := by
  simp only [Sigma.identity, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem sourceGraph_subst {V W : Type} (g a c e : Sigma.Expression V) (σ : V → Sigma.Expression W) :
    (sourceGraph g a c e).subst σ = sourceGraph (g.subst σ) (a.subst σ) (c.subst σ) (e.subst σ) := by
  simp only [sourceGraph, Sigma.InjectiveFiber.fiber, Sigma.InjectiveFiber.fiberBody, Sigma.lift,
    Sigma.subst_sigma, Sigma.subst_subTy, Sigma.subst_subTm, Sigma.subst_weaken,
    Sigma.subst_extend, Sigma.subst_generic, Sigma.subst_pairSub, Sigma.subst_comp, subst_identity]
private theorem lift_subst {V W : Type} (q : Sigma.Expression V) (σ : V → Sigma.Expression W) :
    liftExpr (q.subst σ) = (liftExpr q).subst (fun i => liftExpr (σ i)) := by
  simp only [liftExpr, Term.inl_subst]

/-- Exact agreement with the family under the three original embedding Pis. -/
theorem graph_retained {V : Type} (Γ A C e : Proposition.Expression V) :
    (liftExpr (Sigma.EmbeddingGraph.Original.graph (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e] =
      Fibers.fiber Γ A C e := by
  let θ : Fin 4 → Sigma.Expression (Fin 4) :=
    ![Sigma.pairwiseContext (.var 0) (.var 1), Sigma.pairwiseBody (.var 0) (.var 1),
      Sigma.InjectiveFiber.imageRelation (.var 0) (.var 1) (.var 2) (.var 3),
      Sigma.PathMap.action (.var 0) (.var 1) (.var 2) (.var 3)]
  have h := sourceGraph_subst (.var 0) (.var 1) (.var 2) (.var 3) θ
  change (sourceGraph (.var 0) (.var 1) (.var 2) (.var 3)).subst θ =
    Sigma.EmbeddingGraph.Original.graph (.var 0) (.var 1) (.var 2) (.var 3) at h
  rw [← h, lift_subst, Term.subst_comp]
  change (liftExpr (sourceGraph (.var 0) (.var 1) (.var 2) (.var 3))).subst _ =
    (liftExpr (sourceGraph (.var 0) (.var 1) (.var 2) (.var 3))).subst _
  congr 1
  funext i
  fin_cases i
  · repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j)
  · repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j)
  · rfl
  · rfl
end Graph

namespace Stable
abbrev T := Proposition.Reindexing.theory
variable {V : Type} {Ω : List (Proposition.Judgment V)}
variable {Γ A C e t : Proposition.Expression V}
abbrev Ty (Γ A : Proposition.Expression V) := Derivation T Ω (Proposition.Syntax.family Γ A)
abbrev Tm (Γ A t : Proposition.Expression V) := Derivation T Ω (Proposition.Syntax.term Γ A t)
abbrev Eqn (a b : Proposition.Expression V) := Derivation T Ω (.eq a b)
abbrev target (Γ A C e : Proposition.Expression V) :=
  (Graph.liftExpr (Sigma.EmbeddingGraph.Original.target (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e]
private abbrev liftRule (r : Rule Sigma.signature) : Rule Proposition.signature :=
  (((r.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
private def graphRule : Rule Sigma.signature := {
  parameterCount := 4, hypotheses := 3,
  premise := ![Sigma.family (.var 0) (.var 1), Sigma.family (.var 0) (.var 2),
    Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3)],
  conclusion := .eq (Sigma.EmbeddingGraph.Original.graph (.var 0) (.var 1) (.var 2) (.var 3))
    (Sigma.EmbeddingGraph.Original.target (.var 0) (.var 1) (.var 2) (.var 3)) }
private def graphProof : Derivation Sigma.theory (List.ofFn graphRule.premise) graphRule.conclusion := by
  have h (i : Fin 3) : Derivation Sigma.theory (List.ofFn graphRule.premise) (graphRule.premise i) :=
    .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact Sigma.EmbeddingGraph.Original.graphTarget (h 0) (h 1) (h 2)
private def graphRetained : Derivation T (List.ofFn (liftRule graphRule).premise) (liftRule graphRule).conclusion := by
  apply Proposition.Reindexing.retain.transport
  simpa only [liftRule, Rule.inl, List.map_ofFn, Function.comp_def] using
    ((((graphProof.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule)
local macro "norm" : tactic =>
  `(tactic| (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))))
def graphEq (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Proposition.Syntax.extend Γ A) (Proposition.Syntax.subTy C (Proposition.Syntax.weaken Γ A)) e) :
    Eqn (Ω := Ω) (Fibers.fiber Γ A C e) (target Γ A C e) := by
  have out := Derivation.instantiateRule (Ω := Ω) graphRetained ![Γ,A,C,e]
    (Fin.cases (by convert hA using 1; norm) (Fin.cases (by convert hC using 1; norm)
      (Fin.cases (by convert he using 1; norm) (fun i => nomatch i))))
  change Derivation T Ω (.eq
    ((Graph.liftExpr (Sigma.EmbeddingGraph.Original.graph (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e])
    (target Γ A C e)) at out
  rw [Graph.graph_retained] at out
  exact out

private def recipe {W : Type} (q : Proposition.Expression W) (a b : W → Proposition.Expression V)
    (h : ∀ w, Eqn (Ω := Ω) (a w) (b w)) : Eqn (Ω := Ω) (q.subst a) (q.subst b) := by
  induction q with
  | leaf w => exact h w
  | node op args ih => exact Derivation.congruence op ih
private def contrCongr {G B B' : Proposition.Expression V} (h : Eqn (Ω := Ω) B B') :
    Eqn (Ω := Ω) (Proposition.Contractibility.isContr G B) (Proposition.Contractibility.isContr G B') := by
  have out := recipe (Proposition.Contractibility.isContr (.var 0) (.var 1) : Proposition.Expression (Fin 2))
    ![G,B] ![G,B'] (Fin.cases (.reflexive _) (Fin.cases h (fun i => nomatch i)))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

private def cutBase {n : Nat} (prem : Fin n → Proposition.Judgment V) {out : Proposition.Judgment V}
    (d : Derivation Proposition.theory (List.ofFn prem) out)
    (hs : ∀ i, Derivation T Ω (prem i)) : Derivation T Ω out :=
  (Proposition.Reindexing.retain.transport d).cut (by
    classical
    intro q hq
    let i := Classical.choose (List.mem_ofFn.mp hq)
    have hi : prem i = q := Classical.choose_spec (List.mem_ofFn.mp hq)
    exact hi ▸ hs i)
def closeTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Proposition.Syntax.extend Γ A) (Proposition.Syntax.subTy C (Proposition.Syntax.weaken Γ A)) e)
    (ht : Tm (Ω := Ω) (Fibers.base Γ A C e) (Fibers.input Γ A C e) t) :
    Tm (Ω := Ω) Γ (Proposition.Embedding.isEmbedding Γ A C e) (Fibers.close Γ A C e t) := by
  let prem : Fin 4 → Proposition.Judgment V :=
    ![Proposition.Syntax.family Γ A, Proposition.Syntax.family Γ C,
      Proposition.Syntax.term (Proposition.Syntax.extend Γ A) (Proposition.Syntax.subTy C (Proposition.Syntax.weaken Γ A)) e,
      Proposition.Syntax.term (Fibers.base Γ A C e) (Fibers.input Γ A C e) t]
  have h (i : Fin 4) : Derivation Proposition.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (Fibers.closeTyped (h 0) (h 1) (h 2) (h 3))
    (Fin.cases hA (Fin.cases hC (Fin.cases he (Fin.cases ht (fun i => nomatch i)))))

def inputEqTarget (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Proposition.Syntax.extend Γ A) (Proposition.Syntax.subTy C (Proposition.Syntax.weaken Γ A)) e) :
    Eqn (Ω := Ω) (Fibers.input Γ A C e) (Proposition.Contractibility.isContr (Fibers.base Γ A C e) (target Γ A C e)) :=
  contrCongr (graphEq hA hC he)
private def convertTerm {G B C t : Proposition.Expression V} (ht : Tm (Ω := Ω) G B t) (heq : Eqn (Ω := Ω) B C) :
    Tm (Ω := Ω) G C t :=
  Derivation.conversion _ (Fin.cases (.reflexive _) (Fin.cases heq (Fin.cases (.reflexive _) (fun i => nomatch i)))) ht

def targetToGraphTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Proposition.Syntax.extend Γ A) (Proposition.Syntax.subTy C (Proposition.Syntax.weaken Γ A)) e)
    (ht : Tm (Ω := Ω) (Fibers.base Γ A C e)
      (Proposition.Contractibility.isContr (Fibers.base Γ A C e) (target Γ A C e)) t) :
    Tm (Ω := Ω) (Fibers.base Γ A C e) (Fibers.input Γ A C e) t :=
  convertTerm ht (inputEqTarget hA hC he).symmetric

/-- Uniform contraction of exact encoder K closes to the original embedding family. -/
def fromTargetContractibility (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Proposition.Syntax.extend Γ A) (Proposition.Syntax.subTy C (Proposition.Syntax.weaken Γ A)) e)
    (ht : Tm (Ω := Ω) (Fibers.base Γ A C e)
      (Proposition.Contractibility.isContr (Fibers.base Γ A C e) (target Γ A C e)) t) :
    Tm (Ω := Ω) Γ (Proposition.Embedding.isEmbedding Γ A C e) (Fibers.close Γ A C e t) :=
  closeTyped hA hC he (targetToGraphTyped hA hC he ht)
end Stable
end SquareKit.Internal.DependentJudgments.Proposition.Embedding
