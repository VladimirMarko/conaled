import SquareKit.Internal.DependentJudgments.Sigma.Retract
import SquareKit.Internal.DependentJudgments.Proposition.Contractibility

/-! An open source contraction supplies contractibility with its original center. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition.Retract
open GuardedTheory Proposition.Pairwise
open Sigma.Retract (sourcePremises sourceCenter sourceContraction sourceCenterRule sourceContractionRule sourceCenterDerivation sourceContractionDerivation)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A x H : Expression V}

abbrev pathFamily (Γ A x : Expression V) :=
  Syntax.identity (Syntax.subTy A (Syntax.weaken Γ A))
    (Syntax.subTm x (Syntax.weaken Γ A)) (Syntax.generic Γ A)
private abbrev liftExpression {W : Type} (t : Sigma.Expression W) : Expression W :=
  (((t.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
private abbrev liftRule (r : Rule Sigma.signature) : Rule Proposition.signature :=
  (((r.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
private def fromSigma (r : Rule Sigma.signature)
    (d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Expression V)
    (hs : ∀ i, Derivation theory Ω (((liftRule r).premise i).subst ρ)) :
    Derivation theory Ω ((liftRule r).conclusion.subst ρ) := by
  have retained : Derivation theory (List.ofFn (liftRule r).premise) (liftRule r).conclusion := by
    simpa only [liftRule, Rule.inl, List.map_ofFn, Function.comp_def] using
      ((((d.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule)
  exact Derivation.instantiateRule retained ρ hs

abbrev pairwise (Γ A x H : Expression V) :=
  (liftExpression (Sigma.Retract.pairwise (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,x,H]

def pairwiseTyped (hx : Tm (Ω := Ω) Γ A x)
    (hH : Tm (Ω := Ω) (Syntax.extend Γ A) (pathFamily Γ A x) H) :
    Tm (Ω := Ω) (Syntax.pairwiseContext Γ A) (Syntax.body Γ A) (pairwise Γ A x H) := by
  let r : Rule Sigma.signature := {
    parameterCount := 4, hypotheses := 2,
    premise := ![Sigma.term (.var 0) (.var 1) (.var 2),
      Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.pathFamily (.var 0) (.var 1) (.var 2)) (.var 3)],
    conclusion := Sigma.term (Sigma.pairwiseContext (.var 0) (.var 1)) (Sigma.pairwiseBody (.var 0) (.var 1))
      (Sigma.Retract.pairwise (.var 0) (.var 1) (.var 2) (.var 3)) }
  have d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    Sigma.Retract.pairwiseTyped (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
  have out := fromSigma (Ω := Ω) r d ![Γ,A,x,H]
    (Fin.cases (by convert hx using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
      (Fin.cases (by convert hH using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
        (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))) (fun i => nomatch i)))
  convert out using 1
  change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

def proposition (hA : Ty (Ω := Ω) Γ A) (hx : Tm (Ω := Ω) Γ A x)
    (hH : Tm (Ω := Ω) (Syntax.extend Γ A) (pathFamily Γ A x) H) :
    Derivation theory Ω (Syntax.proposition Γ A) :=
  recognizePairwise hA (pairwiseTyped hx hH)

/-- Package the open contraction without a Pi-substitution axiom. -/
def contractible (hA : Ty (Ω := Ω) Γ A) (hx : Tm (Ω := Ω) Γ A x)
    (hH : Tm (Ω := Ω) (Syntax.extend Γ A) (pathFamily Γ A x) H) :
    Tm (Ω := Ω) Γ (Contractibility.isContr Γ A) (Contractibility.ofProposition Γ A x) :=
  Contractibility.ofPropositionTyped (proposition hA hx hH) hx

/-- Packaging preserves the supplied center by source judgmental equality. -/
def centerRecovery (hA : Ty (Ω := Ω) Γ A) (hx : Tm (Ω := Ω) Γ A x)
    (hH : Tm (Ω := Ω) (Syntax.extend Γ A) (pathFamily Γ A x) H) :
    Equal (Ω := Ω) (Contractibility.first Γ A (Contractibility.contraction Γ A)
      (Contractibility.ofProposition Γ A x)) x :=
  Contractibility.ofPropositionCenter (proposition hA hx hH) hx


variable {X Y x₀ r s R : Expression V}
abbrev retractCenter (Γ X x₀ r : Expression V) := Syntax.subTm r (Syntax.sectionSub Γ X x₀)
abbrev retractContraction (Γ X Y x₀ H r s R : Expression V) :=
  (liftExpression sourceContraction).subst ![Γ,X,Y,x₀,H,r,s,R]
abbrev recoveryFamily (Γ X Y r s : Expression V) :=
  Syntax.identity (Syntax.subTy Y (Syntax.weaken Γ Y))
    (Syntax.subTm r (Syntax.pairSub X (Syntax.weaken Γ Y) s)) (Syntax.generic Γ Y)

variable (hY : Ty (Ω := Ω) Γ Y) (hx : Tm (Ω := Ω) Γ X x₀)
    (hH : Tm (Ω := Ω) (Syntax.extend Γ X) (pathFamily Γ X x₀) H)
    (hr : Tm (Ω := Ω) (Syntax.extend Γ X) (Syntax.subTy Y (Syntax.weaken Γ X)) r)
    (hs : Tm (Ω := Ω) (Syntax.extend Γ Y) (Syntax.subTy X (Syntax.weaken Γ Y)) s)
    (hR : Tm (Ω := Ω) (Syntax.extend Γ Y) (recoveryFamily Γ X Y r s) R)

private def inputs (i : Fin 6) : Derivation theory Ω
    (((liftRule sourceContractionRule).premise i).subst ![Γ,X,Y,x₀,H,r,s,R]) := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => nomatch j)))))) i
  · convert hY using 1
    change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert hx using 1
    change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert hH using 1
    change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k))
  · convert hr using 1
    change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k))
  · convert hs using 1
    change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k))
  · convert hR using 1
    change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
      (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k))

def retractCenterTyped : Tm (Ω := Ω) Γ Y (retractCenter Γ X x₀ r) := by
  have out := fromSigma (Ω := Ω) sourceCenterRule sourceCenterDerivation ![Γ,X,Y,x₀,H,r,s,R]
    (inputs hY hx hH hr hs hR)
  convert out using 1
  change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k))

def retractContractionTyped : Tm (Ω := Ω) (Syntax.extend Γ Y) (pathFamily Γ Y (retractCenter Γ X x₀ r))
    (retractContraction Γ X Y x₀ H r s R) := by
  have out := fromSigma (Ω := Ω) sourceContractionRule sourceContractionDerivation ![Γ,X,Y,x₀,H,r,s,R]
    (inputs hY hx hH hr hs hR)
  convert out using 1
  change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k))

abbrev ofRetract (Γ X Y x₀ r : Expression V) := Contractibility.ofProposition Γ Y (retractCenter Γ X x₀ r)

def ofRetractTyped : Tm (Ω := Ω) Γ (Contractibility.isContr Γ Y) (ofRetract Γ X Y x₀ r) :=
  contractible hY (retractCenterTyped hY hx hH hr hs hR) (retractContractionTyped hY hx hH hr hs hR)

def ofRetractCenter : Equal (Ω := Ω)
    (Contractibility.first Γ Y (Contractibility.contraction Γ Y) (ofRetract Γ X Y x₀ r)) (retractCenter Γ X x₀ r) :=
  centerRecovery hY (retractCenterTyped hY hx hH hr hs hR) (retractContractionTyped hY hx hH hr hs hR)

end SquareKit.Internal.DependentJudgments.Proposition.Retract
