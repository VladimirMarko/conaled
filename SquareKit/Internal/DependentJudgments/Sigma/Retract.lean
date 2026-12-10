import SquareKit.Internal.DependentJudgments.Sigma.PathMap

/-! Source contractions transfer along a retraction with a uniform recovery path. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.Retract
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ X Y x₀ H r s R σ y : Expression V}

abbrev center (Γ X x₀ r : Expression V) := ordinaryApply Γ X x₀ r
abbrev contractionAt (X H σ s : Expression V) := subTm H (pairSub X σ s)
abbrev actionAt (_Γ Δ X Y x₀ H r σ s : Expression V) :=
  ordinaryAp Δ (subTy X σ) (subTy Y σ) (subTm x₀ σ) s
    (contractionAt X H σ s) (subTm r (Sigma.lift Δ X σ))
abbrev transferAt (Γ Δ X Y x₀ H r σ s y R : Expression V) :=
  concat Δ (subTy Y σ) (subTm (center Γ X x₀ r) σ)
    (InjectiveFiber.applyAt X r σ s) y
    (actionAt Γ Δ X Y x₀ H r σ s) R

variable (hY : Ty (Ω := Ω) Γ Y)
    (hx : Tm (Ω := Ω) Γ X x₀)
    (hH : Tm (Ω := Ω) (extend Γ X) (pathFamily Γ X x₀) H)
    (hr : Tm (Ω := Ω) (extend Γ X) (subTy Y (weaken Γ X)) r)
    (hσ : Sub (Ω := Ω) Δ Γ σ)
    (hs : Tm (Ω := Ω) Δ (subTy X σ) s)

def centerTyped : Tm (Ω := Ω) Γ Y (center Γ X x₀ r) :=
  (hr.substitute hx.section).convert (hY.weakenSection hx)

def contractionAtTyped : Tm (Ω := Ω) Δ
    (identity (subTy X σ) (subTm x₀ σ) s) (contractionAt X H σ s) := by
  have hp := Sub.pair hx.family hσ hs
  have over := hx.family.weakenPair hσ hs
  have familyAt := (hx.family.subComp hx.family.weaken hp).transitive (Equal.subTy (.reflexive _) over)
  have leftAt := (hx.subComp hx.family.weaken hp).transitive (Equal.subTm (.reflexive _) over)
  exact (hH.substitute hp).convert
    (((hx.substitute hx.family.weaken).identitySub hx.family.generic hp).transitive
      (Equal.identity familyAt leftAt (hx.family.variablePair hσ hs)))

private def applyPulled {z : Expression V} (hz : Tm (Ω := Ω) Δ (subTy X σ) z) :
    Equal (Ω := Ω)
      (ordinaryApply Δ (subTy X σ) z (subTm r (Sigma.lift Δ X σ)))
      (InjectiveFiber.applyAt X r σ z) :=
  (hr.subComp (InjectiveFiber.liftSub hx.family hσ) hz.section).transitive
    (Equal.subTm (.reflexive _) (InjectiveFiber.liftSection hx.family hσ hz))

private def centerSub : Equal (Ω := Ω)
    (subTm (center Γ X x₀ r) σ) (InjectiveFiber.applyAt X r σ (subTm x₀ σ)) :=
  (hr.subComp hx.section hσ).transitive
    (Equal.subTm (.reflexive _) ((hx.family.pairComp hx.family.context.identity
      (hx.convert hx.family.subId.symmetric) hσ).transitive
        (Equal.pairSub (.reflexive _) hσ.idLeft (.reflexive _))))

def actionAtTyped : Tm (Ω := Ω) Δ
    (identity (subTy Y σ) (subTm (center Γ X x₀ r) σ) (InjectiveFiber.applyAt X r σ s))
    (actionAt Γ Δ X Y x₀ H r σ s) := by
  have hp := Tm.ordinaryAp (hY.substitute hσ)
    (FiberNormalization.pulledMapType hx.family hY hr hσ)
    (hx.substitute hσ) hs (contractionAtTyped hx hH hσ hs)
  exact hp.convert (Equal.identity (.reflexive _)
    ((applyPulled hx hr hσ (hx.substitute hσ)).transitive (centerSub hx hr hσ).symmetric)
    (applyPulled hx hr hσ hs))

def transferAtTyped (hy : Tm (Ω := Ω) Δ (subTy Y σ) y)
    (hR : Tm (Ω := Ω) Δ (identity (subTy Y σ) (InjectiveFiber.applyAt X r σ s) y) R) :
    Tm (Ω := Ω) Δ (identity (subTy Y σ) (subTm (center Γ X x₀ r) σ) y)
      (transferAt Γ Δ X Y x₀ H r σ s y R) :=
  Tm.concat ((centerTyped hY hx hr).substitute hσ)
    (InjectiveFiber.applyAtTerm hx.family hY hr hσ hs) hy
    (actionAtTyped hY hx hH hr hσ hs) hR

abbrev contraction (Γ X Y x₀ H r s R : Expression V) :=
  transferAt Γ (extend Γ Y) X Y x₀ H r (weaken Γ Y) s (generic Γ Y) R

/-- Uniform recovery of Y from X transfers the supplied open contraction. -/
def contractionTyped
    (hs : Tm (Ω := Ω) (extend Γ Y) (subTy X (weaken Γ Y)) s)
    (hR : Tm (Ω := Ω) (extend Γ Y)
      (identity (subTy Y (weaken Γ Y)) (InjectiveFiber.applyAt X r (weaken Γ Y) s) (generic Γ Y)) R) :
    Tm (Ω := Ω) (extend Γ Y) (pathFamily Γ Y (center Γ X x₀ r))
      (contraction Γ X Y x₀ H r s R) :=
  transferAtTyped hY hx hH hr hY.weaken hs hY.generic hR


abbrev pairwise (Γ X x₀ H : Expression V) :=
  let base := InjectiveFiber.genericBase Γ X
  let first := InjectiveFiber.genericFirst Γ X
  let second := InjectiveFiber.genericSecond Γ X
  let x := subTm x₀ base
  let a := contractionAt X H base first
  let b := contractionAt X H base second
  concat (pairwiseContext Γ X) (subTy X base) first x second
    (InjectiveFiber.reverse (pairwiseContext Γ X) (subTy X base) x first a) b

/-- An open contraction supplies pairwise paths, entirely in the source theory. -/
def pairwiseTyped : Tm (Ω := Ω) (pairwiseContext Γ X) (pairwiseBody Γ X) (pairwise Γ X x₀ H) := by
  have hb := InjectiveFiber.genericBaseSub hx.family
  have hf := InjectiveFiber.genericFirstTerm hx.family
  have hs := InjectiveFiber.genericSecondTerm hx.family
  have hx' := hx.substitute hb
  have ha := contractionAtTyped hx hH hb hf
  have hc := contractionAtTyped hx hH hb hs
  have hp := Tm.concat hf hx' hs (InjectiveFiber.reverseTerm hx' hf ha) hc
  exact hp.convert (Equal.identity
    (hx.family.subComp hx.family.weaken (pairwiseDuplicateDerivation hx.family).weaken).symmetric
    (.reflexive _) (.reflexive _))

/-- Exact open premises consumed by the generic retract rule. -/
abbrev sourcePremises : Fin 6 → Sigma.Judgment (Fin 8) :=
  ![Sigma.family (.var 0) (.var 2),
    Sigma.term (.var 0) (.var 1) (.var 3),
    Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.pathFamily (.var 0) (.var 1) (.var 3)) (.var 4),
    Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 5),
    Sigma.term (Sigma.extend (.var 0) (.var 2)) (Sigma.subTy (.var 1) (Sigma.weaken (.var 0) (.var 2))) (.var 6),
    Sigma.term (Sigma.extend (.var 0) (.var 2))
      (Sigma.identity (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 2)))
        (Sigma.InjectiveFiber.applyAt (.var 1) (.var 5) (Sigma.weaken (.var 0) (.var 2)) (.var 6)) (Sigma.generic (.var 0) (.var 2))) (.var 7)]

abbrev sourceCenter : Sigma.Expression (Fin 8) := Sigma.Retract.center (.var 0) (.var 1) (.var 3) (.var 5)
abbrev sourceContraction : Sigma.Expression (Fin 8) := Sigma.Retract.contraction
  (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
abbrev sourceCenterRule : Rule Sigma.signature := {
  parameterCount := 8, hypotheses := 6, premise := sourcePremises,
  conclusion := Sigma.term (.var 0) (.var 2) sourceCenter }
abbrev sourceContractionRule : Rule Sigma.signature := {
  parameterCount := 8, hypotheses := 6, premise := sourcePremises,
  conclusion := Sigma.term (Sigma.extend (.var 0) (.var 2)) (Sigma.pathFamily (.var 0) (.var 2) sourceCenter) sourceContraction }
private def sourceHypothesis (i : Fin 6) : Derivation Sigma.theory (List.ofFn sourcePremises) (sourcePremises i) :=
  .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
def sourceCenterDerivation : Derivation Sigma.theory (List.ofFn sourceCenterRule.premise) sourceCenterRule.conclusion :=
  Sigma.Retract.centerTyped (sourceHypothesis 0) (sourceHypothesis 1) (sourceHypothesis 3)
def sourceContractionDerivation : Derivation Sigma.theory (List.ofFn sourceContractionRule.premise) sourceContractionRule.conclusion :=
  Sigma.Retract.contractionTyped (sourceHypothesis 0) (sourceHypothesis 1) (sourceHypothesis 2)
    (sourceHypothesis 3) (sourceHypothesis 4) (sourceHypothesis 5)


end SquareKit.Internal.DependentJudgments.Sigma.Retract
