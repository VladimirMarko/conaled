import SquareKit.Internal.DependentJudgments.Sigma.FiberPathProposition
import SquareKit.Internal.DependentJudgments.Finite.HigherIdentity

/-! Finite codomains supply the exact path-fiber proposition witness under arbitrary substitution. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.FiberPathProposition
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Finite.Fiber
variable {V : Type} {Ω : List (Finite.Judgment V)}
variable {Γ A B e x y p n : Finite.Expression V}
abbrev liftExpr {W : Type} (q : Sigma.Expression W) : Finite.Expression W :=
  ((((((q.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
abbrev liftRule (r : Rule Sigma.signature) : Rule Finite.signature :=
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

abbrev image (Γ A e x : Finite.Expression V) :=
  (liftExpr (Sigma.FiberPathEncoding.image (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,e,x]
abbrev imagePath (Γ A B e x y : Finite.Expression V) :=
  Finite.Fiber.identity B (image Γ A e x) (image Γ A e y)
abbrev domainPath (A x y : Finite.Expression V) := Finite.Fiber.identity A x y
abbrev actionBody (Γ A B e x y : Finite.Expression V) :=
  (liftExpr (Sigma.FiberPathEncoding.actionBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))).subst ![Γ,A,B,e,x,y]
abbrev targetBody (Γ A B e x y p : Finite.Expression V) :=
  Finite.Fiber.identity (Finite.Fiber.subTy (imagePath Γ A B e x y) (Finite.Fiber.weaken Γ (domainPath A x y)))
    (actionBody Γ A B e x y) (Finite.Fiber.subTm p (Finite.Fiber.weaken Γ (domainPath A x y)))

private theorem lift_subst {U W : Type} (t : Sigma.Expression U) (ρ : U → Sigma.Expression W) :
    liftExpr (t.subst ρ) = (liftExpr t).subst (fun i => liftExpr (ρ i)) := by
  simp only [liftExpr, Term.inl_subst]
private theorem action_arity (Γ A B e x y p : Finite.Expression V) :
    (liftExpr (Sigma.FiberPathEncoding.actionBody (.var 0 : Sigma.Expression (Fin 7)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))).subst ![Γ,A,B,e,x,y,p] =
      actionBody Γ A B e x y := by
  let ren : Fin 6 → Sigma.Expression (Fin 7) := fun i => .var i.castSucc
  have hr := Sigma.FiberPathProposition.SyntaxNat.action_subst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) ren
  change (Sigma.FiberPathEncoding.actionBody (.var 0 : Sigma.Expression (Fin 6)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).subst ren =
    Sigma.FiberPathEncoding.actionBody (.var 0 : Sigma.Expression (Fin 7)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) at hr
  rw [← hr, lift_subst, Term.subst_comp]
  unfold actionBody
  congr 1
  funext i
  fin_cases i <;> rfl

theorem targetBody_retained (Γ A B e x y p : Finite.Expression V) :
    (liftExpr (Sigma.FiberPathEncoding.targetBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))).subst ![Γ,A,B,e,x,y,p] =
      targetBody Γ A B e x y p := by
  change FinitaryTerm.node _ _ = FinitaryTerm.node _ _
  congr 1
  funext i
  fin_cases i
  · repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j)
  · exact action_arity Γ A B e x y p
  · repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j)

def imageTyped (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) : Tm (Ω := Ω) Γ B (image Γ A e x) := by
  let r : Rule Sigma.signature := {
    parameterCount := 5, hypotheses := 3,
    premise := ![Sigma.family (.var 0) (.var 2),
      Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3),
      Sigma.term (.var 0) (.var 1) (.var 4)],
    conclusion := Sigma.term (.var 0) (.var 2) (Sigma.FiberPathEncoding.image (.var 0) (.var 1) (.var 3) (.var 4)) }
  have h (i : Fin 3) : Derivation Sigma.theory (List.ofFn r.premise) (r.premise i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have out := fromSigma (Ω := Ω) r (Sigma.FiberPathEncoding.imageTyped (h 0) (h 1) (h 2)) ![Γ,A,B,e,x]
    (Fin.cases (by convert hB using 1; norm) (Fin.cases (by convert he using 1; norm)
      (Fin.cases (by convert hx using 1; norm) (fun i => nomatch i))))
  convert out using 1
  norm

def actionBodyTyped (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y) :
    Tm (Ω := Ω) (Finite.Fiber.extend Γ (domainPath A x y))
      (Finite.Fiber.subTy (imagePath Γ A B e x y) (Finite.Fiber.weaken Γ (domainPath A x y)))
      (actionBody Γ A B e x y) := by
  let r : Rule Sigma.signature := {
    parameterCount := 6, hypotheses := 4,
    premise := ![Sigma.family (.var 0) (.var 2),
      Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3),
      Sigma.term (.var 0) (.var 1) (.var 4), Sigma.term (.var 0) (.var 1) (.var 5)],
    conclusion := Sigma.term (Sigma.extend (.var 0) (Sigma.FiberPathEncoding.domainPath (.var 1) (.var 4) (.var 5)))
      (Sigma.subTy (Sigma.FiberPathEncoding.imagePath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
        (Sigma.weaken (.var 0) (Sigma.FiberPathEncoding.domainPath (.var 1) (.var 4) (.var 5))))
      (Sigma.FiberPathEncoding.actionBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) }
  have h (i : Fin 4) : Derivation Sigma.theory (List.ofFn r.premise) (r.premise i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have out := fromSigma (Ω := Ω) r (Sigma.FiberPathEncoding.actionBodyTyped (h 0) (h 1) (h 2) (h 3)) ![Γ,A,B,e,x,y]
    (Fin.cases (by convert hB using 1; norm) (Fin.cases (by convert he using 1; norm)
      (Fin.cases (by convert hx using 1; norm) (Fin.cases (by convert hy using 1; norm) (fun i => nomatch i)))))
  convert out using 1
  norm

def targetBodyProposition (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (imagePath Γ A (Finite.Syntax.fiber n) e x y) p) :
    PropTy (Ω := Ω) (Finite.Fiber.extend Γ (domainPath A x y))
      (targetBody Γ A (Finite.Syntax.fiber n) e x y p) :=
  Finite.HigherIdentity.identityProposition
    (propositionSub (finiteIdentityProposition hn (imageTyped (finiteType hn) he hx)
      (imageTyped (finiteType hn) he hy)) (Finite.HigherIdentity.identityType hx hy).weaken)
    (actionBodyTyped (finiteType hn) he hx hy)
    (hp.substitute (Finite.HigherIdentity.identityType hx hy).weaken)

def targetBodyOpen (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (imagePath Γ A (Finite.Syntax.fiber n) e x y) p) :=
  propositionOpen (targetBodyProposition hn he hx hy hp)

variable {Δ σ : Finite.Expression V}
/-- Reapply in the generic-K context without converting the pulled finite family to a new spelling. -/
def targetBodyPropositionUnder (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (hs : Sub (Ω := Ω) Δ Γ σ)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Δ A)
      (Finite.Fiber.subTy (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) (Finite.Fiber.weaken Δ A)) e)
    (hx : Tm (Ω := Ω) Δ A x) (hy : Tm (Ω := Ω) Δ A y)
    (hp : Tm (Ω := Ω) Δ (imagePath Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y) p) :
    PropTy (Ω := Ω) (Finite.Fiber.extend Δ (domainPath A x y))
      (targetBody Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p) :=
  Finite.HigherIdentity.identityProposition
    (propositionSub (finiteIdentityPropositionUnder hn hs
      (imageTyped ((finiteType hn).substitute hs) he hx)
      (imageTyped ((finiteType hn).substitute hs) he hy)) (Finite.HigherIdentity.identityType hx hy).weaken)
    (actionBodyTyped ((finiteType hn).substitute hs) he hx hy)
    (hp.substitute (Finite.HigherIdentity.identityType hx hy).weaken)

abbrev retainedTargetBody (Γ A B e x y p : Finite.Expression V) :=
  (liftExpr (Sigma.FiberPathEncoding.targetBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))).subst ![Γ,A,B,e,x,y,p]

def targetBodyOpenRetainedUnder (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (hs : Sub (Ω := Ω) Δ Γ σ)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Δ A)
      (Finite.Fiber.subTy (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) (Finite.Fiber.weaken Δ A)) e)
    (hx : Tm (Ω := Ω) Δ A x) (hy : Tm (Ω := Ω) Δ A y)
    (hp : Tm (Ω := Ω) Δ (imagePath Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y) p) :
    Tm (Ω := Ω)
      (pairwiseContext (Finite.Fiber.extend Δ (domainPath A x y))
        (retainedTargetBody Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p))
      (pairwiseBody (Finite.Fiber.extend Δ (domainPath A x y))
        (retainedTargetBody Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p))
      (openWitness (Finite.Fiber.extend Δ (domainPath A x y))
        (retainedTargetBody Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p)
        (witness (retainedTargetBody Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p))) := by
  unfold retainedTargetBody
  rw [targetBody_retained]
  exact propositionOpen (targetBodyPropositionUnder hn hs he hx hy hp)

end SquareKit.Internal.DependentJudgments.Finite.FiberPathProposition
