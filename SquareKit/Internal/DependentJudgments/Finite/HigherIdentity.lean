import SquareKit.Internal.DependentJudgments.Sigma.HigherIdentity
import SquareKit.Internal.DependentJudgments.Finite.FiberAuthoring

/-! Identity propositionhood retained in the finite source theory. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.HigherIdentity
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Finite.Fiber
variable {V : Type} {Ω : List (Finite.Judgment V)}
variable {Γ A x y d : Finite.Expression V}
private abbrev liftExpr {W : Type} (q : Sigma.Expression W) : Finite.Expression W :=
  ((((((q.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private abbrev liftRule (r : Rule Sigma.signature) : Rule Finite.signature :=
  ((((((r.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private def fromSigma (r : Rule Sigma.signature)
    (d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Finite.Expression V)
    (hs : ∀ i, Derivation Finite.Fiber.theory Ω (((liftRule r).premise i).subst ρ)) :
    Derivation Finite.Fiber.theory Ω ((liftRule r).conclusion.subst ρ) := by
  have base : Derivation Finite.theory (List.ofFn (liftRule r).premise) (liftRule r).conclusion := by
    simpa only [liftRule, Rule.inl, List.map_ofFn, Function.comp_def] using
      (((((((d.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule).inl IndexedBase.rule).inl LocalLogic.rule).inl Finite.rule)
  exact Derivation.instantiateRule (Finite.Reindexing.retain.transport base) ρ hs
local macro "norm" : tactic =>
  `(tactic| (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))))
private abbrev premises : Fin 3 → Sigma.Judgment (Fin 5) :=
  ![Sigma.term (.var 0) (.var 1) (.var 2), Sigma.term (.var 0) (.var 1) (.var 3),
    Sigma.term (Sigma.pairwiseContext (.var 0) (.var 1)) (Sigma.pairwiseBody (.var 0) (.var 1)) (.var 4)]
private def template := Sigma.HigherIdentity.identityOpen (Ω := List.ofFn premises)
  (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
  (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩))

private def identityRule : Rule Sigma.signature := {
    parameterCount := 5, hypotheses := 3, premise := premises,
    conclusion := Sigma.term (Sigma.pairwiseContext (.var 0) (Sigma.identity (.var 1) (.var 2) (.var 3)))
      (Sigma.pairwiseBody (.var 0) (Sigma.identity (.var 1) (.var 2) (.var 3))) template.1}

def identityOpen (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hd : Tm (Ω := Ω) (pairwiseContext Γ A) (pairwiseBody Γ A) d) :
    Σ t, Tm (Ω := Ω) (pairwiseContext Γ (Finite.Fiber.identity A x y))
      (pairwiseBody Γ (Finite.Fiber.identity A x y)) t := by
  have out := fromSigma (Ω := Ω) identityRule template.2 ![Γ,A,x,y,d]
    (Fin.cases (by convert hx using 1; norm)
      (Fin.cases (by convert hy using 1; norm)
        (Fin.cases (by convert hd using 1; norm) (fun i => nomatch i))))
  refine ⟨(liftExpr template.1).subst ![Γ,A,x,y,d], ?_⟩
  convert out using 1
  norm

def identityType (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y) :
    Ty (Ω := Ω) Γ (Finite.Fiber.identity A x y) := by
  let r : Rule Sigma.signature := {
    parameterCount := 4, hypotheses := 2,
    premise := ![Sigma.term (.var 0) (.var 1) (.var 2), Sigma.term (.var 0) (.var 1) (.var 3)],
    conclusion := Sigma.family (.var 0) (Sigma.identity (.var 1) (.var 2) (.var 3))}
  have d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    Sigma.Tm.identity (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
  have out := fromSigma (Ω := Ω) r d ![Γ,A,x,y]
    (Fin.cases (by convert hx using 1; norm) (Fin.cases (by convert hy using 1; norm) (fun i => nomatch i)))
  convert out using 1
  norm

def identityProposition (hA : PropTy (Ω := Ω) Γ A)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y) :
    PropTy (Ω := Ω) Γ (Finite.Fiber.identity A x y) := by
  obtain ⟨t,ht⟩ := identityOpen hx hy (propositionOpen hA)
  exact recognize (identityType hx hy) (pairwiseAbstract (identityType hx hy) ht)

variable {Δ σ n Q u v p ap : Finite.Expression V}

def finiteHigherProposition (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (hx : Tm (Ω := Ω) Γ (Finite.Syntax.fiber n) x)
    (hy : Tm (Ω := Ω) Γ (Finite.Syntax.fiber n) y)
    (hu : Tm (Ω := Ω) Γ (Finite.Fiber.identity (Finite.Syntax.fiber n) x y) u)
    (hv : Tm (Ω := Ω) Γ (Finite.Fiber.identity (Finite.Syntax.fiber n) x y) v) :
    PropTy (Ω := Ω) Γ (Finite.Fiber.identity (Finite.Fiber.identity (Finite.Syntax.fiber n) x y) u v) :=
  identityProposition (finiteIdentityProposition hn hx hy) hu hv

/-- Includes the weakened finite path family and the generic-q context of K. -/
def finiteGraphSecondProposition (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (hs : Sub (Ω := Ω) Δ Γ σ)
    (hx : Tm (Ω := Ω) Δ (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) x)
    (hy : Tm (Ω := Ω) Δ (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) y)
    (hQ : Ty (Ω := Ω) Δ Q)
    (hap : Tm (Ω := Ω) (Finite.Fiber.extend Δ Q)
      (Finite.Fiber.subTy (Finite.Fiber.identity (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) x y)
        (Finite.Fiber.weaken Δ Q)) ap)
    (hp : Tm (Ω := Ω) Δ (Finite.Fiber.identity (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) x y) p) :
    PropTy (Ω := Ω) (Finite.Fiber.extend Δ Q)
      (Finite.Fiber.identity
        (Finite.Fiber.subTy (Finite.Fiber.identity (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) x y)
          (Finite.Fiber.weaken Δ Q)) ap (Finite.Fiber.subTm p (Finite.Fiber.weaken Δ Q))) :=
  identityProposition
    (propositionSub (finiteIdentityPropositionUnder hn hs hx hy) hQ.weaken)
    hap (hp.substitute hQ.weaken)

/-- An explicit source term for the pairwise identity judgment required by propFiberPath. -/
def finiteGraphSecondOpen (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (hs : Sub (Ω := Ω) Δ Γ σ)
    (hx : Tm (Ω := Ω) Δ (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) x)
    (hy : Tm (Ω := Ω) Δ (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) y)
    (hQ : Ty (Ω := Ω) Δ Q)
    (hap : Tm (Ω := Ω) (Finite.Fiber.extend Δ Q)
      (Finite.Fiber.subTy (Finite.Fiber.identity (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) x y)
        (Finite.Fiber.weaken Δ Q)) ap)
    (hp : Tm (Ω := Ω) Δ (Finite.Fiber.identity (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) x y) p) :=
  propositionOpen (finiteGraphSecondProposition hn hs hx hy hQ hap hp)

end SquareKit.Internal.DependentJudgments.Finite.HigherIdentity
