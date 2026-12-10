import SquareKit.Internal.DependentJudgments.Sigma.FiberPathClosure
import SquareKit.Internal.DependentJudgments.Sigma.MapReindexing

/-! The original path-action graph and the fiber-path encoder's target family. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.EmbeddingGraph
open GuardedTheory FiberPathClosure
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A B Q T t e x y p σ : Expression V}

private def recipe {W : Type} (t : Expression W) (a b : W → Expression V)
    (h : ∀ w, Equal (Ω := Ω) (a w) (b w)) : Equal (Ω := Ω) (t.subst a) (t.subst b) := by
  induction t with
  | leaf w => exact h w
  | node op args ih => exact Derivation.congruence op ih

private def bodyOverCongr {g a b e x y p q q' : Expression V} (hq : Equal (Ω := Ω) q q') :
    Equal (Ω := Ω) (bodyOver g a b e x y p q) (bodyOver g a b e x y p q') := by
  have hw : Equal (Ω := Ω) (weaken g q) (weaken g q') :=
    Derivation.congruence (T := Sigma.theory) (.inl (.inl .weaken))
      (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hg : Equal (Ω := Ω) (extend g q) (extend g q') :=
    Derivation.congruence (T := Sigma.theory) (.inl (.inl .extend))
      (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hv : Equal (Ω := Ω) (generic g q) (generic g q') :=
    Derivation.congruence (T := Sigma.theory) (.inl (.inl .generic))
      (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hl := recipe (Sigma.lift (.var 0) (.var 1) (.var 2) : Expression (Fin 3))
    ![extend g q,a,weaken g q] ![extend g q',a,weaken g q']
    (Fin.cases hg (Fin.cases (.reflexive _) (Fin.cases hw (fun i => nomatch i))))
  have hl' : Equal (Ω := Ω) (Sigma.lift (extend g q) a (weaken g q)) (Sigma.lift (extend g q') a (weaken g q')) := by
    convert hl using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  have ha := PathMapComparison.apCongr hg (Equal.subTy (.reflexive a) hw) (Equal.subTy (.reflexive b) hw)
    (Equal.subTm (.reflexive x) hw) (Equal.subTm (.reflexive y) hw) hv (Equal.subTm (.reflexive e) hl')
  exact Equal.identity (Equal.subTy (.reflexive _) hw) ha (Equal.subTm (.reflexive _) hw)

variable (hσ : Sub (Ω := Ω) Δ Γ σ) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)

/-- Graph of the path action, with arbitrary base change and target path. -/
abbrev graphAt (Δ Q R act σ p : Expression V) :=
  InjectiveFiber.fiber Δ (subTy Q σ) (subTy R σ)
    (subTm act (Sigma.lift Δ Q σ)) p

def graphAtTarget : Equal (Ω := Ω)
    (graphAt Δ (identity A x y) (FiberPathEncoding.imagePath Γ A B e x y)
      (FiberPathEncoding.actionBody Γ A B e x y) σ p)
    (FiberPathEncoding.target Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) p) := by
  have hbody : Equal (Ω := Ω)
      (InjectiveFiber.fiberBody Δ (subTy (identity A x y) σ)
        (subTy (FiberPathEncoding.imagePath Γ A B e x y) σ)
        (subTm (FiberPathEncoding.actionBody Γ A B e x y) (Sigma.lift Δ (identity A x y) σ)) p)
      (FiberPathEncoding.targetBody Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) p) :=
    (Equal.identity (Equal.subTy (imagePathSub hσ hB he hx hy) (.reflexive _))
      (actionSub hσ hB he hx hy) (.reflexive _)).transitive (bodyOverCongr (hx.identitySub hy hσ))
  exact Derivation.congruence (T := Sigma.theory) (.inr .sigma)
    (Fin.cases (hx.identitySub hy hσ) (Fin.cases hbody (fun i => nomatch i)))

private def actionOverCongr {g a b e x y q q' : Expression V} (hq : Equal (Ω := Ω) q q') :
    Equal (Ω := Ω) (actionOver g a b e x y q) (actionOver g a b e x y q') := by
  have hw : Equal (Ω := Ω) (weaken g q) (weaken g q') :=
    Derivation.congruence (T := Sigma.theory) (.inl (.inl .weaken))
      (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hg : Equal (Ω := Ω) (extend g q) (extend g q') :=
    Derivation.congruence (T := Sigma.theory) (.inl (.inl .extend))
      (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hv : Equal (Ω := Ω) (generic g q) (generic g q') :=
    Derivation.congruence (T := Sigma.theory) (.inl (.inl .generic))
      (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hl := recipe (Sigma.lift (.var 0) (.var 1) (.var 2) : Expression (Fin 3))
    ![extend g q,a,weaken g q] ![extend g q',a,weaken g q']
    (Fin.cases hg (Fin.cases (.reflexive _) (Fin.cases hw (fun i => nomatch i))))
  have hl' : Equal (Ω := Ω) (Sigma.lift (extend g q) a (weaken g q)) (Sigma.lift (extend g q') a (weaken g q')) := by
    convert hl using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  exact PathMapComparison.apCongr hg (Equal.subTy (.reflexive a) hw) (Equal.subTy (.reflexive b) hw)
    (Equal.subTm (.reflexive x) hw) (Equal.subTm (.reflexive y) hw) hv (Equal.subTm (.reflexive e) hl')

private def graphAtCongr {Δ Q Q' R R' act act' σ p : Expression V}
    (hQ : Equal (Ω := Ω) Q Q') (hR : Equal (Ω := Ω) R R') (ha : Equal (Ω := Ω) act act') :
    Equal (Ω := Ω) (graphAt Δ Q R act σ p) (graphAt Δ Q' R' act' σ p) := by
  have out := recipe (graphAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) : Expression (Fin 6))
    ![Δ,Q,R,act,σ,p] ![Δ,Q',R',act',σ,p]
    (Fin.cases (.reflexive _) (Fin.cases hQ (Fin.cases hR (Fin.cases ha
      (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (fun i => nomatch i)))))))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

namespace Original
abbrev G (Γ A : Expression V) := pairwiseContext Γ A
abbrev s (Γ A : Expression V) := InjectiveFiber.genericBase Γ A
abbrev X (Γ A : Expression V) := subTy A (s Γ A)
abbrev Y (Γ A C : Expression V) := subTy C (s Γ A)
abbrev map (Γ A e : Expression V) := subTm e (Sigma.lift (G Γ A) A (s Γ A))
abbrev firstPoint (Γ A : Expression V) := InjectiveFiber.genericFirst Γ A
abbrev secondPoint (Γ A : Expression V) := InjectiveFiber.genericSecond Γ A
abbrev R (Γ A C e : Expression V) := InjectiveFiber.imageRelation Γ A C e
abbrev H (Γ A C e : Expression V) := extend (G Γ A) (R Γ A C e)
abbrev w (Γ A C e : Expression V) := weaken (G Γ A) (R Γ A C e)
abbrev graph (Γ A C e : Expression V) :=
  graphAt (H Γ A C e) (pairwiseBody Γ A) (R Γ A C e) (PathMap.action Γ A C e) (w Γ A C e) (generic (G Γ A) (R Γ A C e))
abbrev target (Γ A C e : Expression V) :=
  FiberPathEncoding.target (H Γ A C e) (subTy (X Γ A) (w Γ A C e))
    (subTy (Y Γ A C) (w Γ A C e))
    (subTm (map Γ A e) (Sigma.lift (H Γ A C e) (X Γ A) (w Γ A C e)))
    (subTm (firstPoint Γ A) (w Γ A C e)) (subTm (secondPoint Γ A) (w Γ A C e)) (generic (G Γ A) (R Γ A C e))

variable {C : Expression V} (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e)

def domainEq : Equal (Ω := Ω) (pairwiseBody Γ A) (identity (X Γ A) (firstPoint Γ A) (secondPoint Γ A)) :=
  Equal.identity (hA.subComp hA.weaken (pairwiseDuplicateDerivation hA).weaken) (.reflexive _) (.reflexive _)
def imageEq : Equal (Ω := Ω) (R Γ A C e) (FiberPathEncoding.imagePath (G Γ A) (X Γ A) (Y Γ A C) (map Γ A e) (firstPoint Γ A) (secondPoint Γ A)) :=
  Equal.identity (.reflexive _)
    (MapReindexing.applyPulled hA he (InjectiveFiber.genericBaseSub hA) (InjectiveFiber.genericFirstTerm hA)).symmetric
    (MapReindexing.applyPulled hA he (InjectiveFiber.genericBaseSub hA) (InjectiveFiber.genericSecondTerm hA)).symmetric

def actionEq : Equal (Ω := Ω) (PathMap.action Γ A C e)
    (FiberPathEncoding.actionBody (G Γ A) (X Γ A) (Y Γ A C) (map Γ A e) (firstPoint Γ A) (secondPoint Γ A)) := by
  have hs := InjectiveFiber.genericBaseSub hA
  have hQ := PathMapComparison.bodyTyped hA
  have hm := (he.subComp (InjectiveFiber.liftSub hA hs)
    (InjectiveFiber.liftSub (hA.substitute hs) hQ.weaken)).transitive
      (Equal.subTm (.reflexive _) (PathMapComparison.liftComp hs hQ.weaken hA))
  have out : Equal (Ω := Ω) (PathMap.action Γ A C e)
      (actionOver (G Γ A) (X Γ A) (Y Γ A C) (map Γ A e) (firstPoint Γ A) (secondPoint Γ A) (pairwiseBody Γ A)) :=
    PathMapComparison.apCongr (.reflexive _) (hA.subComp hs hQ.weaken).symmetric
      (hC.subComp hs hQ.weaken).symmetric (.reflexive _) (.reflexive _) (.reflexive _) hm.symmetric
  exact out.transitive (actionOverCongr (domainEq hA))

/-- The actual original embedding graph equals the encoder K at the generic x,y,p. -/
def graphTarget : Equal (Ω := Ω) (graph Γ A C e) (target Γ A C e) := by
  have hR := InjectiveFiber.imageRelationType hA hC he
  have hs := InjectiveFiber.genericBaseSub hA
  have out := graphAtCongr (Δ := H Γ A C e) (σ := w Γ A C e)
    (p := generic (G Γ A) (R Γ A C e)) (domainEq hA) (imageEq hA he) (actionEq hA hC he)
  exact out.transitive (graphAtTarget hR.weaken (hC.substitute hs)
    (FiberNormalization.pulledMapType hA hC he hs) (InjectiveFiber.genericFirstTerm hA) (InjectiveFiber.genericSecondTerm hA))
end Original

end SquareKit.Internal.DependentJudgments.Sigma.EmbeddingGraph
