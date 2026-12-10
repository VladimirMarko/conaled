import SquareKit.Internal.DependentJudgments.Finite.FiberPathContraction
import SquareKit.Internal.DependentJudgments.Proposition.FiberPathContractibility
import SquareKit.Internal.DependentJudgments.Finite.FiberPathProposition

/-! Finite injectivity contracts the exact fibers of the source path action. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.FiberPathContractibility
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory Finite.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Finite.Judgment V)}
private abbrev liftExpr := @Finite.FiberPathProposition.liftExpr
private abbrev liftRule := Finite.FiberPathProposition.liftRule
private def fromSigma (r : Rule Sigma.signature)
    (d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Finite.Expression V)
    (hs : ∀ i, Derivation Finite.Fiber.theory Ω (((liftRule r).premise i).subst ρ)) :
    Derivation Finite.Fiber.theory Ω ((liftRule r).conclusion.subst ρ) := by
  have base : Derivation Finite.theory (List.ofFn (liftRule r).premise) (liftRule r).conclusion := by
    simpa only [liftRule, Finite.FiberPathProposition.liftRule, Rule.inl, List.map_ofFn, Function.comp_def] using
      (((((((d.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule).inl IndexedBase.rule).inl LocalLogic.rule).inl Finite.rule)
  exact Derivation.instantiateRule (Finite.Reindexing.retain.transport base) ρ hs
local macro "norm" : tactic =>
  `(tactic| (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))))
namespace Template
open SquareKit.Internal.DependentJudgments.Sigma
private abbrev G : Sigma.Expression (Fin 7) := .var 0
private abbrev A : Sigma.Expression (Fin 7) := .var 1
private abbrev B : Sigma.Expression (Fin 7) := .var 2
private abbrev e : Sigma.Expression (Fin 7) := .var 3
private abbrev x : Sigma.Expression (Fin 7) := .var 4
private abbrev y : Sigma.Expression (Fin 7) := .var 5
private abbrev p : Sigma.Expression (Fin 7) := .var 6
private abbrev prem : Fin 5 → Sigma.Judgment (Fin 7) := ![
  Sigma.family G B, Sigma.term (Sigma.extend G A) (Sigma.subTy B (Sigma.weaken G A)) e,
  Sigma.term G A x, Sigma.term G A y, Sigma.term G (FiberPathEncoding.imagePath G A B e x y) p]
private def hyp (i : Fin 5) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
private abbrev K := FiberPathEncoding.target G A B e x y p
private abbrev D := Sigma.extend G K
private abbrev s := Sigma.weaken G K
private abbrev A' := Sigma.subTy A s
private abbrev B' := Sigma.subTy B s
private abbrev e' := FiberPathSubstitution.pulledMap D A e s
private abbrev x' := Sigma.subTm x s
private abbrev y' := Sigma.subTm y s
private abbrev p' := Sigma.subTm p s
private def kTyped := FiberPathEncoding.targetTyped (hyp 0) (hyp 1) (hyp 2) (hyp 3) (hyp 4)
private def hx : Sigma.Tm (Ω := List.ofFn prem) G A x := hyp 2
private def he : Sigma.Tm (Ω := List.ofFn prem) (Sigma.extend G A) (Sigma.subTy B (Sigma.weaken G A)) e := hyp 1
private def eTyped : Sigma.Tm (Ω := List.ofFn prem) (Sigma.extend D A') (Sigma.subTy B' (Sigma.weaken D A')) e' :=
  (he.substitute (Sigma.InjectiveFiber.liftSub hx.family kTyped.weaken)).convert
    (FiberPathSubstitution.bodyTypeSub (hyp 0) (hyp 2) kTyped.weaken)
private def pTyped := FiberPathSubstitution.pathTyped (hyp 0) (hyp 1) (hyp 2) (hyp 3) (hyp 4) kTyped.weaken
private abbrev kRule : Rule Sigma.signature := { parameterCount := 7, hypotheses := 5, premise := prem, conclusion := Sigma.family G K }
private abbrev eRule : Rule Sigma.signature := { parameterCount := 7, hypotheses := 5, premise := prem, conclusion := Sigma.term (Sigma.extend D A') (Sigma.subTy B' (Sigma.weaken D A')) e' }
private abbrev pRule : Rule Sigma.signature := { parameterCount := 7, hypotheses := 5, premise := prem, conclusion := Sigma.term D (FiberPathEncoding.imagePath D A' B' e' x' y') p' }
end Template
variable {Γ A B e x y p n : Finite.Expression V}
abbrev target (Γ A B e x y p : Finite.Expression V) := (liftExpr Template.K).subst ![Γ,A,B,e,x,y,p]
private abbrev pulledMap (Δ A e σ : Finite.Expression V) := Finite.Fiber.subTm e (Finite.Fiber.lift Δ A σ)
private def hypotheses (hB : Finite.Fiber.Ty (Ω := Ω) Γ B)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A B e x y) p) :
    ∀ i, Derivation Finite.Fiber.theory Ω (((liftRule Template.kRule).premise i).subst ![Γ,A,B,e,x,y,p]) :=
  Fin.cases (by convert hB using 1; norm) (Fin.cases (by convert he using 1; norm)
    (Fin.cases (by convert hx using 1; norm) (Fin.cases (by convert hy using 1; norm)
      (Fin.cases (by convert hp using 1; norm) (fun i => nomatch i)))))
def targetTyped (hB : Finite.Fiber.Ty (Ω := Ω) Γ B)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A B e x y) p) :
    Finite.Fiber.Ty (Ω := Ω) Γ (target Γ A B e x y p) := by
  have out := fromSigma Template.kRule Template.kTyped ![Γ,A,B,e,x,y,p] (hypotheses hB he hx hy hp)
  convert out using 1
  norm
private abbrev kContext (Γ A B e x y p : Finite.Expression V) := Finite.Fiber.extend Γ (target Γ A B e x y p)
private abbrev kWeaken (Γ A B e x y p : Finite.Expression V) := Finite.Fiber.weaken Γ (target Γ A B e x y p)
private def pulledMapTyped (hB : Finite.Fiber.Ty (Ω := Ω) Γ B)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A B e x y) p) :
    Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend (kContext Γ A B e x y p) (Finite.Fiber.subTy A (kWeaken Γ A B e x y p)))
      (Finite.Fiber.subTy (Finite.Fiber.subTy B (kWeaken Γ A B e x y p)) (Finite.Fiber.weaken (kContext Γ A B e x y p) (Finite.Fiber.subTy A (kWeaken Γ A B e x y p))))
      (pulledMap (kContext Γ A B e x y p) A e (kWeaken Γ A B e x y p)) := by
  have out := fromSigma Template.eRule Template.eTyped ![Γ,A,B,e,x,y,p] (hypotheses hB he hx hy hp)
  convert out using 1
  norm
private def pulledPathTyped (hB : Finite.Fiber.Ty (Ω := Ω) Γ B)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A B e x y) p) :
    Finite.Fiber.Tm (Ω := Ω) (kContext Γ A B e x y p)
      (Finite.FiberPathProposition.imagePath (kContext Γ A B e x y p)
        (Finite.Fiber.subTy A (kWeaken Γ A B e x y p)) (Finite.Fiber.subTy B (kWeaken Γ A B e x y p))
        (pulledMap (kContext Γ A B e x y p) A e (kWeaken Γ A B e x y p))
        (Finite.Fiber.subTm x (kWeaken Γ A B e x y p)) (Finite.Fiber.subTm y (kWeaken Γ A B e x y p)))
      (Finite.Fiber.subTm p (kWeaken Γ A B e x y p)) := by
  have out := fromSigma Template.pRule Template.pTyped ![Γ,A,B,e,x,y,p] (hypotheses hB he hx hy hp)
  convert out using 1
  norm

private abbrev secondBody (Γ A B e x y p : Finite.Expression V) :=
  Finite.FiberPathProposition.retainedTargetBody (kContext Γ A B e x y p)
    (Finite.Fiber.subTy A (kWeaken Γ A B e x y p)) (Finite.Fiber.subTy B (kWeaken Γ A B e x y p))
    (pulledMap (kContext Γ A B e x y p) A e (kWeaken Γ A B e x y p))
    (Finite.Fiber.subTm x (kWeaken Γ A B e x y p)) (Finite.Fiber.subTm y (kWeaken Γ A B e x y p)) (Finite.Fiber.subTm p (kWeaken Γ A B e x y p))
private abbrev secondContext (Γ A B e x y p : Finite.Expression V) :=
  Finite.Fiber.extend (kContext Γ A B e x y p)
    (Finite.Fiber.identity (Finite.Fiber.subTy A (kWeaken Γ A B e x y p)) (Finite.Fiber.subTm x (kWeaken Γ A B e x y p)) (Finite.Fiber.subTm y (kWeaken Γ A B e x y p)))
private abbrev secondWitness (Γ A B e x y p : Finite.Expression V) :=
  openWitness (secondContext Γ A B e x y p) (secondBody Γ A B e x y p) (witness (secondBody Γ A B e x y p))
private def secondWitnessTyped (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A (Finite.Syntax.fiber n) e x y) p) :
    Finite.Fiber.Tm (Ω := Ω) (pairwiseContext (secondContext Γ A (Finite.Syntax.fiber n) e x y p) (secondBody Γ A (Finite.Syntax.fiber n) e x y p))
      (pairwiseBody (secondContext Γ A (Finite.Syntax.fiber n) e x y p) (secondBody Γ A (Finite.Syntax.fiber n) e x y p))
      (secondWitness Γ A (Finite.Syntax.fiber n) e x y p) :=
  Finite.FiberPathProposition.targetBodyOpenRetainedUnder hn (targetTyped (finiteType hn) he hx hy hp).weaken
    (pulledMapTyped (finiteType hn) he hx hy hp) (hx.substitute (targetTyped (finiteType hn) he hx hy hp).weaken)
    (hy.substitute (targetTyped (finiteType hn) he hx hy hp).weaken) (pulledPathTyped (finiteType hn) he hx hy hp)

private abbrev liftPropositionRule (r : Rule Proposition.signature) : Rule Finite.signature :=
  ((r.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private abbrev rule := liftPropositionRule Sigma.FiberPathDecoding.Closure.closedContractibilityRule
private def retained : Derivation Finite.Fiber.theory (List.ofFn rule.premise) rule.conclusion := by
  have d := Sigma.FiberPathDecoding.Closure.closedContractibilityDerivation
  have l := LocalLogic.Reindexing.retainStableProposition.transport ((d.inl IndexedBase.rule).inl LocalLogic.rule)
  have f := Finite.Reindexing.retainStableLocalLogic.transport (l.inl Finite.rule)
  simpa only [rule, liftPropositionRule, Rule.inl, List.map_ofFn, Function.comp_def] using f

private abbrev source (Γ A B e x y p : Finite.Expression V) :=
  (liftExpr (Sigma.FiberPathEncoding.source (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))).subst ![Γ,A,B,e,x,y,p]
private abbrev pathFamily (Γ P c : Finite.Expression V) :=
  Finite.Fiber.identity (Finite.Fiber.subTy P (Finite.Fiber.weaken Γ P)) (Finite.Fiber.subTm c (Finite.Fiber.weaken Γ P)) (Finite.Fiber.generic Γ P)
private abbrev liftProposition {W : Type} (q : Proposition.Expression W) : Finite.Expression W :=
  ((q.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
abbrev isContr (Γ K : Finite.Expression V) :=
  (liftProposition (Proposition.Contractibility.isContr (.var 0) (.var 1))).subst ![Γ,K]
private abbrev closedWitness (Γ A B e x y p c H v : Finite.Expression V) :=
  (liftProposition (Proposition.Contractibility.ofProposition (.var 0)
    (Proposition.StableContractibility.liftExpression Sigma.FiberPathDecoding.Closure.closedK)
    (Proposition.StableContractibility.liftExpression Sigma.FiberPathDecoding.Closure.closedCenter))).subst ![Γ,A,B,e,x,y,p,c,H,v]
variable {c H : Finite.Expression V}
private abbrev instPrem (Γ A B e x y p c H v : Finite.Expression V) (i : Fin 8) :=
  (rule.premise i).subst ![Γ,A,B,e,x,y,p,c,H,v]
private def prem0 {v : Finite.Expression V} (hB : Finite.Fiber.Ty (Ω := Ω) Γ B) :
    Derivation Finite.Fiber.theory Ω (instPrem Γ A B e x y p c H v 0) := by
  convert hB using 1
  norm
private def prem1 {v : Finite.Expression V} (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e) :
    Derivation Finite.Fiber.theory Ω (instPrem Γ A B e x y p c H v 1) := by
  convert he using 1
  norm
private def prem2 {v : Finite.Expression V} (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) :
    Derivation Finite.Fiber.theory Ω (instPrem Γ A B e x y p c H v 2) := by
  convert hx using 1
  norm
private def prem3 {v : Finite.Expression V} (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y) :
    Derivation Finite.Fiber.theory Ω (instPrem Γ A B e x y p c H v 3) := by
  convert hy using 1
  norm
private def prem4 {v : Finite.Expression V} (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A B e x y) p) :
    Derivation Finite.Fiber.theory Ω (instPrem Γ A B e x y p c H v 4) := by
  convert hp using 1
  norm
namespace Syntax
open SquareKit.Internal.DependentJudgments.Sigma
variable {U W : Type}
@[local simp] private theorem identity_subst (A x y : Sigma.Expression U) (ρ : U → Sigma.Expression W) :
  (Sigma.identity A x y).subst ρ = Sigma.identity (A.subst ρ) (x.subst ρ) (y.subst ρ) := by
  simp only [Sigma.identity, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1; funext i; fin_cases i <;> rfl
@[local simp] private theorem reflexivity_subst (A x : Sigma.Expression U) (ρ : U → Sigma.Expression W) :
  (Sigma.reflexivity A x).subst ρ = Sigma.reflexivity (A.subst ρ) (x.subst ρ) := by
  simp only [Sigma.reflexivity, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1; funext i; fin_cases i <;> rfl
@[local simp] private theorem source_subst (Γ A B e x y p : Sigma.Expression U) (ρ : U → Sigma.Expression W) :
    (Sigma.FiberPathEncoding.source Γ A B e x y p).subst ρ = Sigma.FiberPathEncoding.source
      (Γ.subst ρ) (A.subst ρ) (B.subst ρ) (e.subst ρ) (x.subst ρ) (y.subst ρ) (p.subst ρ) := by
  simp [Sigma.FiberPathEncoding.source, Sigma.FiberPathEncoding.fiber, Sigma.FiberPathEncoding.body,
    Sigma.FiberPathEncoding.left, Sigma.FiberPathEncoding.right, Sigma.FiberPathEncoding.image,
    Sigma.ordinaryApply, Sigma.pair]
@[local simp] private theorem targetBody_subst (Γ A B e x y p : Sigma.Expression U) (ρ : U → Sigma.Expression W) :
    (Sigma.FiberPathEncoding.targetBody Γ A B e x y p).subst ρ = Sigma.FiberPathEncoding.targetBody
      (Γ.subst ρ) (A.subst ρ) (B.subst ρ) (e.subst ρ) (x.subst ρ) (y.subst ρ) (p.subst ρ) := by
  change (Sigma.identity _ _ _).subst ρ = Sigma.identity _ _ _
  rw [identity_subst]
  congr 1
  · simp [Sigma.FiberPathEncoding.imagePath, Sigma.FiberPathEncoding.domainPath,
      Sigma.FiberPathEncoding.image, Sigma.ordinaryApply]
  · exact Sigma.FiberPathProposition.SyntaxNat.action_subst Γ A B e x y ρ
  · simp only [Sigma.subst_subTm, Sigma.subst_weaken, Sigma.FiberPathEncoding.domainPath, identity_subst]
@[local simp] theorem target_subst (Γ A B e x y p : Sigma.Expression U) (ρ : U → Sigma.Expression W) :
    (Sigma.FiberPathEncoding.target Γ A B e x y p).subst ρ = Sigma.FiberPathEncoding.target
      (Γ.subst ρ) (A.subst ρ) (B.subst ρ) (e.subst ρ) (x.subst ρ) (y.subst ρ) (p.subst ρ) := by
  change (Sigma.sigma _ _).subst ρ = Sigma.sigma _ _
  rw [Sigma.subst_sigma]
  congr 1
  · exact identity_subst A x y ρ
  · exact targetBody_subst Γ A B e x y p ρ
end Syntax
private theorem lift_subst {U W : Type} (t : Sigma.Expression U) (ρ : U → Sigma.Expression W) :
    liftExpr (t.subst ρ) = (liftExpr t).subst (fun i => liftExpr (ρ i)) := by
  simp only [liftExpr, Finite.FiberPathProposition.liftExpr, Term.inl_subst]
private abbrev source10 : Sigma.Expression (Fin 10) :=
  Sigma.FiberPathEncoding.source (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
private theorem source_arity (Γ A B e x y p c H v : Finite.Expression V) :
    (liftExpr source10).subst ![Γ,A,B,e,x,y,p,c,H,v] = source Γ A B e x y p := by
  let ren : Fin 7 → Sigma.Expression (Fin 10) := ![.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6]
  have hs := Syntax.source_subst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) ren
  change (Sigma.FiberPathEncoding.source (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).subst ren = source10 at hs
  rw [← hs, lift_subst, Term.subst_comp]
  unfold source
  congr 1; funext i; fin_cases i <;> rfl
private theorem target_arity (Γ A B e x y p c H v : Finite.Expression V) :
    (liftExpr Sigma.FiberPathDecoding.Closure.closedK).subst ![Γ,A,B,e,x,y,p,c,H,v] = target Γ A B e x y p := by
  let ren : Fin 7 → Sigma.Expression (Fin 10) := ![.var 0,.var 1,.var 2,.var 3,.var 4,.var 5,.var 6]
  have hs := Syntax.target_subst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) ren
  change Template.K.subst ren = Sigma.FiberPathDecoding.Closure.closedK at hs
  rw [← hs, lift_subst, Term.subst_comp]
  unfold target
  congr 1; funext i; fin_cases i <;> rfl
private abbrev liftAtom {W : Type} (q : Sigma.Judgment W) : Finite.Judgment W :=
  ((((((q.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private theorem term_lift {W : Type} (g a d : Sigma.Expression W) (ρ : W → Finite.Expression V) :
    (liftAtom (Sigma.term g a d)).subst ρ = Finite.Fiber.term ((liftExpr g).subst ρ) ((liftExpr a).subst ρ) ((liftExpr d).subst ρ) := by
  norm
private theorem path_lift {W : Type} (g a c k : Sigma.Expression W) (ρ : W → Finite.Expression V) :
    (liftAtom (Sigma.term (Sigma.extend g a) (Sigma.pathFamily g a c) k)).subst ρ =
      Finite.Fiber.term (Finite.Fiber.extend ((liftExpr g).subst ρ) ((liftExpr a).subst ρ))
        (pathFamily ((liftExpr g).subst ρ) ((liftExpr a).subst ρ) ((liftExpr c).subst ρ)) ((liftExpr k).subst ρ) := by
  norm
private def prem5 {v : Finite.Expression V} (hc : Finite.Fiber.Tm (Ω := Ω) Γ (source Γ A B e x y p) c) :
    Derivation Finite.Fiber.theory Ω (instPrem Γ A B e x y p c H v 5) := by
  have eqn := term_lift (.var 0) source10 (.var 7) ![Γ,A,B,e,x,y,p,c,H,v]
  change instPrem Γ A B e x y p c H v 5 = Finite.Fiber.term Γ ((liftExpr source10).subst ![Γ,A,B,e,x,y,p,c,H,v]) c at eqn
  rw [source_arity] at eqn
  exact eqn.symm ▸ hc
private def prem6 {v : Finite.Expression V} (hH : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ (source Γ A B e x y p)) (pathFamily Γ (source Γ A B e x y p) c) H) :
    Derivation Finite.Fiber.theory Ω (instPrem Γ A B e x y p c H v 6) := by
  have eqn := path_lift (.var 0) source10 (.var 7) (.var 8) ![Γ,A,B,e,x,y,p,c,H,v]
  change instPrem Γ A B e x y p c H v 6 = Finite.Fiber.term (Finite.Fiber.extend Γ ((liftExpr source10).subst ![Γ,A,B,e,x,y,p,c,H,v]))
    (pathFamily Γ ((liftExpr source10).subst ![Γ,A,B,e,x,y,p,c,H,v]) c) H at eqn
  rw [source_arity] at eqn
  exact eqn.symm ▸ hH
private abbrev ctx10 := Sigma.FiberPathDecoding.Closure.KContext (.var 0 : Sigma.Expression (Fin 10)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
private abbrev weaken10 := Sigma.FiberPathDecoding.Closure.KWeaken (.var 0 : Sigma.Expression (Fin 10)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
private abbrev domain10 := Sigma.FiberPathDecoding.Closure.pulledDomain (.var 1 : Sigma.Expression (Fin 10)) (.var 4) (.var 5) weaken10
private abbrev body10 := Sigma.FiberPathDecoding.Closure.pulledBody ctx10 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) weaken10
private theorem body_eval (Γ A B e x y p c H v : Finite.Expression V) :
    (liftExpr body10).subst ![Γ,A,B,e,x,y,p,c,H,v] = secondBody Γ A B e x y p := by
  let args : Fin 7 → Sigma.Expression (Fin 10) := ![ctx10, Sigma.subTy (.var 1) weaken10,
    Sigma.subTy (.var 2) weaken10, Sigma.FiberPathSubstitution.pulledMap ctx10 (.var 1) (.var 3) weaken10,
    Sigma.subTm (.var 4) weaken10, Sigma.subTm (.var 5) weaken10, Sigma.subTm (.var 6) weaken10]
  have h := Syntax.targetBody_subst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) args
  change (Sigma.FiberPathEncoding.targetBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).subst args = body10 at h
  rw [← h, lift_subst, Term.subst_comp]
  unfold secondBody Finite.FiberPathProposition.retainedTargetBody
  congr 1
  funext i
  fin_cases i
  · convert congrArg (fun k => Finite.Fiber.extend Γ k) (target_arity Γ A B e x y p c H v) using 1 <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))
  · convert congrArg (fun k => Finite.Fiber.subTy A (Finite.Fiber.weaken Γ k)) (target_arity Γ A B e x y p c H v) using 1 <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))
  · convert congrArg (fun k => Finite.Fiber.subTy B (Finite.Fiber.weaken Γ k)) (target_arity Γ A B e x y p c H v) using 1 <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))
  · convert congrArg (fun k => pulledMap (Finite.Fiber.extend Γ k) A e (Finite.Fiber.weaken Γ k)) (target_arity Γ A B e x y p c H v) using 1 <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))
  · convert congrArg (fun k => Finite.Fiber.subTm x (Finite.Fiber.weaken Γ k)) (target_arity Γ A B e x y p c H v) using 1 <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))
  · convert congrArg (fun k => Finite.Fiber.subTm y (Finite.Fiber.weaken Γ k)) (target_arity Γ A B e x y p c H v) using 1 <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))
  · convert congrArg (fun k => Finite.Fiber.subTm p (Finite.Fiber.weaken Γ k)) (target_arity Γ A B e x y p c H v) using 1 <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))
private theorem context_eval (Γ A B e x y p c H v : Finite.Expression V) :
    (liftExpr (Sigma.extend ctx10 domain10)).subst ![Γ,A,B,e,x,y,p,c,H,v] = secondContext Γ A B e x y p := by
  let k := (liftExpr Sigma.FiberPathDecoding.Closure.closedK).subst ![Γ,A,B,e,x,y,p,c,H,v]
  have h : (liftExpr (Sigma.extend ctx10 domain10)).subst ![Γ,A,B,e,x,y,p,c,H,v] =
      Finite.Fiber.extend (Finite.Fiber.extend Γ k) (Finite.Fiber.identity (Finite.Fiber.subTy A (Finite.Fiber.weaken Γ k)) (Finite.Fiber.subTm x (Finite.Fiber.weaken Γ k)) (Finite.Fiber.subTm y (Finite.Fiber.weaken Γ k))) := by
    repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
  dsimp only [k] at h
  rw [target_arity] at h
  exact h
private theorem uniform_lift {W : Type} (g a d : Sigma.Expression W) (ρ : W → Finite.Expression V) :
    (liftAtom (Sigma.term (Sigma.pairwiseContext g a) (Sigma.pairwiseBody g a) d)).subst ρ =
      Finite.Fiber.term (pairwiseContext ((liftExpr g).subst ρ) ((liftExpr a).subst ρ))
        (pairwiseBody ((liftExpr g).subst ρ) ((liftExpr a).subst ρ)) ((liftExpr d).subst ρ) := by
  norm
private def prem7 {v : Finite.Expression V}
    (hv : Finite.Fiber.Tm (Ω := Ω) (pairwiseContext (secondContext Γ A B e x y p) (secondBody Γ A B e x y p))
      (pairwiseBody (secondContext Γ A B e x y p) (secondBody Γ A B e x y p)) v) :
    Derivation Finite.Fiber.theory Ω (instPrem Γ A B e x y p c H v 7) := by
  have eqn := uniform_lift (Sigma.extend ctx10 domain10) body10 (.var 9) ![Γ,A,B,e,x,y,p,c,H,v]
  change instPrem Γ A B e x y p c H v 7 =
    Finite.Fiber.term (pairwiseContext ((liftExpr (Sigma.extend ctx10 domain10)).subst ![Γ,A,B,e,x,y,p,c,H,v]) ((liftExpr body10).subst ![Γ,A,B,e,x,y,p,c,H,v]))
      (pairwiseBody ((liftExpr (Sigma.extend ctx10 domain10)).subst ![Γ,A,B,e,x,y,p,c,H,v]) ((liftExpr body10).subst ![Γ,A,B,e,x,y,p,c,H,v])) v at eqn
  rw [context_eval, body_eval] at eqn
  exact eqn.symm ▸ hv
private def withWitnesses {v : Finite.Expression V} (hB : Finite.Fiber.Ty (Ω := Ω) Γ B)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A B e x y) p)
    (hc : Finite.Fiber.Tm (Ω := Ω) Γ (source Γ A B e x y p) c)
    (hH : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ (source Γ A B e x y p)) (pathFamily Γ (source Γ A B e x y p) c) H)
    (hv : Finite.Fiber.Tm (Ω := Ω) (pairwiseContext (secondContext Γ A B e x y p) (secondBody Γ A B e x y p))
      (pairwiseBody (secondContext Γ A B e x y p) (secondBody Γ A B e x y p)) v) :
    Derivation Finite.Fiber.theory Ω (rule.conclusion.subst ![Γ,A,B,e,x,y,p,c,H,v]) :=
  Derivation.instantiateRule retained ![Γ,A,B,e,x,y,p,c,H,v]
    (Fin.cases (prem0 hB) (Fin.cases (prem1 he) (Fin.cases (prem2 hx) (Fin.cases (prem3 hy)
      (Fin.cases (prem4 hp) (Fin.cases (prem5 hc) (Fin.cases (prem6 hH) (Fin.cases (prem7 hv) (fun i => nomatch i)))))))))
private abbrev liftPropositionAtom {W : Type} (q : Proposition.Judgment W) : Finite.Judgment W :=
  ((q.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private theorem contractibility_lift {W : Type} (g a t : Proposition.Expression W) (ρ : W → Finite.Expression V) :
    (liftPropositionAtom (Proposition.Syntax.term g (Proposition.Contractibility.isContr g a) t)).subst ρ =
      Finite.Fiber.term ((liftProposition g).subst ρ) (isContr ((liftProposition g).subst ρ) ((liftProposition a).subst ρ)) ((liftProposition t).subst ρ) := by
  norm
private theorem conclusion_eq (Γ A B e x y p c H v : Finite.Expression V) :
    rule.conclusion.subst ![Γ,A,B,e,x,y,p,c,H,v] =
    Finite.Fiber.term Γ (isContr Γ (target Γ A B e x y p)) (closedWitness Γ A B e x y p c H v) := by
  have out := contractibility_lift (.var 0) (Proposition.StableContractibility.liftExpression Sigma.FiberPathDecoding.Closure.closedK)
    (Proposition.Contractibility.ofProposition (.var 0)
      (Proposition.StableContractibility.liftExpression Sigma.FiberPathDecoding.Closure.closedK)
      (Proposition.StableContractibility.liftExpression Sigma.FiberPathDecoding.Closure.closedCenter)) ![Γ,A,B,e,x,y,p,c,H,v]
  change rule.conclusion.subst ![Γ,A,B,e,x,y,p,c,H,v] =
    Finite.Fiber.term Γ (isContr Γ ((liftExpr Sigma.FiberPathDecoding.Closure.closedK).subst ![Γ,A,B,e,x,y,p,c,H,v])) (closedWitness Γ A B e x y p c H v) at out
  rw [target_arity] at out
  exact out

private def withSourceContraction (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A (Finite.Syntax.fiber n) e x y) p)
    (hc : Finite.Fiber.Tm (Ω := Ω) Γ (source Γ A (Finite.Syntax.fiber n) e x y p) c)
    (hH : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ (source Γ A (Finite.Syntax.fiber n) e x y p))
      (pathFamily Γ (source Γ A (Finite.Syntax.fiber n) e x y p) c) H) :
    Finite.Fiber.Tm (Ω := Ω) Γ (isContr Γ (target Γ A (Finite.Syntax.fiber n) e x y p))
      (closedWitness Γ A (Finite.Syntax.fiber n) e x y p c H (secondWitness Γ A (Finite.Syntax.fiber n) e x y p)) := by
  have out := withWitnesses (finiteType hn) he hx hy hp hc hH (secondWitnessTyped hn he hx hy hp)
  rw [conclusion_eq] at out
  exact out
private abbrev finiteSourceCenter (Γ A n e x y p : Finite.Expression V) :=
  Finite.FiberPathContraction.center Γ A (Finite.Syntax.fiber n) e x y p
    (Finite.FiberPathContraction.fiberWitness Γ A n e y)
private abbrev finiteSourceContraction (Γ A n e x y p : Finite.Expression V) :=
  Finite.FiberPathContraction.openTerm Γ A (Finite.Syntax.fiber n) e x y p
    (Finite.FiberPathContraction.fiberWitness Γ A n e y)
abbrev finiteWitness (Γ A n e x y p : Finite.Expression V) :=
  closedWitness Γ A (Finite.Syntax.fiber n) e x y p (finiteSourceCenter Γ A n e x y p)
    (finiteSourceContraction Γ A n e x y p) (secondWitness Γ A (Finite.Syntax.fiber n) e x y p)
variable {d : Finite.Expression V}
/-- Finite injectivity supplies every source witness required by the actual closed retract. -/
def contractibleTyped (hA : Finite.Fiber.Ty (Ω := Ω) Γ A) (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A (Finite.Syntax.fiber n) e x y) p)
    (hinj : Finite.Fiber.Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e) (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    Finite.Fiber.Tm (Ω := Ω) Γ (isContr Γ (target Γ A (Finite.Syntax.fiber n) e x y p)) (finiteWitness Γ A n e x y p) :=
  withSourceContraction hn he hx hy hp (Finite.FiberPathContraction.centerTyped hA hn he hx hy hp hinj)
    (Finite.FiberPathContraction.openContraction hA hn he hx hy hp hinj).2
end SquareKit.Internal.DependentJudgments.Finite.FiberPathContractibility
