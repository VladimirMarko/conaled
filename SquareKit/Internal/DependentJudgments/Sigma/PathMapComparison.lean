import SquareKit.Internal.DependentJudgments.OrdinaryActionReindexing
import SquareKit.Internal.DependentJudgments.Sigma.PathMap

/-! The generic path action specializes to ordinary ap, including reflexive computation. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.PathMapComparison
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ Θ A C t x y p σ τ : Expression V}
private def retainRule (r : Rule Contextual.signature)
    (d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Expression V)
    (hs : ∀ i, Derivation Sigma.theory Ω (((r.inl Sigma.extraSignature).premise i).subst ρ)) :
    Derivation Sigma.theory Ω ((r.inl Sigma.extraSignature).conclusion.subst ρ) := by
  have retained : Derivation Sigma.theory (List.ofFn (r.inl Sigma.extraSignature).premise) (r.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain d
  exact Derivation.instantiateRule retained ρ hs

private def recipe {W : Type} (r : Expression W) (a b : W → Expression V)
    (h : ∀ w, Equal (Ω := Ω) (a w) (b w)) : Equal (Ω := Ω) (r.subst a) (r.subst b) := by
  induction r with
  | leaf w => exact h w
  | node op args ih => exact Derivation.congruence op ih

def apCongr {g g' a a' c c' x x' y y' p p' t t' : Expression V}
    (hg : Equal (Ω := Ω) g g') (ha : Equal (Ω := Ω) a a') (hc : Equal (Ω := Ω) c c')
    (hx : Equal (Ω := Ω) x x') (hy : Equal (Ω := Ω) y y') (hp : Equal (Ω := Ω) p p') (ht : Equal (Ω := Ω) t t') :
    Equal (Ω := Ω) (ordinaryAp g a c x y p t) (ordinaryAp g' a' c' x' y' p' t') := by
  have h := recipe (ordinaryAp (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) : Expression (Fin 7))
    ![g,a,c,x,y,p,t] ![g',a',c',x',y',p',t']
    (Fin.cases hg (Fin.cases ha (Fin.cases hc (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases ht (fun i => nomatch i))))))))
  convert h using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

def ordinaryApSub (hC : Ty (Ω := Ω) Γ C)
    (ht : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) t)
    (hx : Tm (Ω := Ω) Γ A x) (hσ : Sub (Ω := Ω) Δ Γ σ)
    (hy : Tm (Ω := Ω) Γ A y) (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Equal (Ω := Ω) (subTm (ordinaryAp Γ A C x y p t) σ)
      (ordinaryAp Δ (subTy A σ) (subTy C σ) (subTm x σ) (subTm y σ) (subTm p σ) (subTm t (Sigma.lift Δ A σ))) := by
  let r : Rule Contextual.signature := {
    parameterCount := 9, hypotheses := 6,
    premise := ![Contextual.family (.var 0) (.var 3),
      Contextual.term (Contextual.extend (.var 0) (.var 2)) (Contextual.subTy (.var 3) (Contextual.weaken (.var 0) (.var 2))) (.var 4),
      Contextual.term (.var 0) (.var 2) (.var 5), Contextual.substitution (.var 1) (.var 0) (.var 8),
      Contextual.term (.var 0) (.var 2) (.var 6), Contextual.term (.var 0) (Contextual.identity (.var 2) (.var 5) (.var 6)) (.var 7)],
    conclusion := .eq (Contextual.subTm (Contextual.ordinaryAp (.var 0) (.var 2) (.var 3) (.var 5) (.var 6) (.var 7) (.var 4)) (.var 8))
      (Contextual.ordinaryAp (.var 1) (Contextual.subTy (.var 2) (.var 8)) (Contextual.subTy (.var 3) (.var 8))
        (Contextual.subTm (.var 5) (.var 8)) (Contextual.subTm (.var 6) (.var 8)) (Contextual.subTm (.var 7) (.var 8))
        (Contextual.subTm (.var 4) (Contextual.lift (.var 1) (.var 2) (.var 8)))) }
  have hh (i : Fin 6) : Derivation Contextual.theory (List.ofFn r.premise) (r.premise i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion :=
    Contextual.OrdinaryActionReindexing.ordinaryApSub (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5)
  have h := retainRule (Ω := Ω) r d ![Γ,Δ,A,C,t,x,y,p,σ]
    (Fin.cases (by convert hC using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl)
      (Fin.cases (by convert ht using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j)))
        (Fin.cases (by convert hx using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl)
          (Fin.cases (by convert hσ using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl)
            (Fin.cases (by convert hy using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl)
              (Fin.cases (by convert hp using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))) (fun i => nomatch i)))))))
  convert h using 1
  repeat' first | rfl | (change Atom.eq _ _ = Atom.eq _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

-- Structural lift laws are retained from the existing Contextual derivations.
def liftComp (hσ : Sub (Ω := Ω) Δ Γ σ) (hτ : Sub (Ω := Ω) Θ Δ τ) (hA : Ty (Ω := Ω) Γ A) :
    Equal (Ω := Ω) (comp (Sigma.lift Δ A σ) (Sigma.lift Θ (subTy A σ) τ)) (Sigma.lift Θ A (comp σ τ)) := by
  let r : Rule Contextual.signature := {
    parameterCount := 6, hypotheses := 3,
    premise := ![Contextual.substitution (.var 1) (.var 0) (.var 4), Contextual.substitution (.var 2) (.var 1) (.var 5), Contextual.family (.var 0) (.var 3)],
    conclusion := .eq (Contextual.comp (Contextual.lift (.var 1) (.var 3) (.var 4)) (Contextual.lift (.var 2) (Contextual.subTy (.var 3) (.var 4)) (.var 5)))
      (Contextual.lift (.var 2) (.var 3) (Contextual.comp (.var 4) (.var 5))) }
  have hh (i : Fin 3) : Derivation Contextual.theory (List.ofFn r.premise) (r.premise i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion := Contextual.Sub.liftComp (hh 0) (hh 1) (hh 2)
  have h := retainRule (Ω := Ω) r d ![Γ,Δ,Θ,A,σ,τ]
    (Fin.cases (by convert hσ using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl)
      (Fin.cases (by convert hτ using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl)
        (Fin.cases (by convert hA using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl) (fun i => nomatch i))))
  convert h using 1
  repeat' first | rfl | (change Atom.eq _ _ = Atom.eq _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

def liftId (hA : Ty (Ω := Ω) Γ A) : Equal (Ω := Ω) (Sigma.lift Γ A (identitySub Γ)) (identitySub (extend Γ A)) := by
  let r : Rule Contextual.signature := {
    parameterCount := 2, hypotheses := 1, premise := ![Contextual.family (.var 0) (.var 1)],
    conclusion := .eq (Contextual.lift (.var 0) (.var 1) (Contextual.identitySub (.var 0))) (Contextual.identitySub (Contextual.extend (.var 0) (.var 1))) }
  have hh : Derivation Contextual.theory (List.ofFn r.premise) (r.premise 0) := .hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)
  have d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion := Contextual.Ty.liftId hh
  have h := retainRule (Ω := Ω) r d ![Γ,A] (Fin.cases (by convert hA using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl) (fun i => nomatch i))
  convert h using 1
  repeat' first | rfl | (change Atom.eq _ _ = Atom.eq _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

abbrev point (Γ A x y p : Expression V) :=
  pairSub (pairwiseBody Γ A) (pairwiseMap Γ A (identitySub Γ) x y) p
abbrev first (Γ A : Expression V) := subTm (InjectiveFiber.genericFirst Γ A) (weaken (pairwiseContext Γ A) (pairwiseBody Γ A))
abbrev second (Γ A : Expression V) := subTm (InjectiveFiber.genericSecond Γ A) (weaken (pairwiseContext Γ A) (pairwiseBody Γ A))
abbrev genericPath (Γ A : Expression V) := generic (pairwiseContext Γ A) (pairwiseBody Γ A)

variable (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (ht : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) t)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y) (hp : Tm (Ω := Ω) Γ (identity A x y) p)
def bodyTyped : Ty (Ω := Ω) (pairwiseContext Γ A) (pairwiseBody Γ A) :=
  (hA.generic.substitute (pairwiseDuplicateDerivation hA).weaken).identity (pairwiseDuplicateDerivation hA).generic

def pairPointTyped : Sub (Ω := Ω) Γ (pairwiseContext Γ A) (pairwiseMap Γ A (identitySub Γ) x y) :=
  pairwiseMapDerivation hA hA.context.identity (hx.convert hA.subId.symmetric) (hy.convert hA.subId.symmetric)
def pointProofTyped : Tm (Ω := Ω) Γ (subTy (pairwiseBody Γ A) (pairwiseMap Γ A (identitySub Γ) x y)) p :=
  hp.convert ((pairwiseBodySub hA hA.context.identity (hx.convert hA.subId.symmetric) (hy.convert hA.subId.symmetric)).transitive
    (Equal.identity hA.subId (.reflexive _) (.reflexive _))).symmetric

def pointTyped : Sub (Ω := Ω) Γ (PathMap.context Γ A) (point Γ A x y p) :=
  Sub.pair (bodyTyped hA) (pairPointTyped hA hx hy) (pointProofTyped hA hx hy hp)
def pointProjection : Equal (Ω := Ω)
    (comp (weaken (pairwiseContext Γ A) (pairwiseBody Γ A)) (point Γ A x y p)) (pairwiseMap Γ A (identitySub Γ) x y) :=
  (bodyTyped hA).weakenPair (pairPointTyped hA hx hy) (pointProofTyped hA hx hy hp)

def baseTyped : Sub (Ω := Ω) (PathMap.context Γ A) Γ (PathMap.base Γ A) :=
  (InjectiveFiber.genericBaseSub hA).comp (bodyTyped hA).weaken

def baseAt : Equal (Ω := Ω) (comp (PathMap.base Γ A) (point Γ A x y p)) (identitySub Γ) :=
  ((InjectiveFiber.genericBaseSub hA).assoc (bodyTyped hA).weaken (pointTyped hA hx hy hp)).transitive
    ((Equal.comp (.reflexive _) (pointProjection hA hx hy hp)).transitive
      (InjectiveFiber.genericBaseAt hA hA.context.identity (hx.convert hA.subId.symmetric) (hy.convert hA.subId.symmetric)))

def firstTyped : Tm (Ω := Ω) (PathMap.context Γ A) (subTy A (PathMap.base Γ A)) (first Γ A) :=
  ((InjectiveFiber.genericFirstTerm hA).substitute (bodyTyped hA).weaken).convert
    (hA.subComp (InjectiveFiber.genericBaseSub hA) (bodyTyped hA).weaken)
def secondTyped : Tm (Ω := Ω) (PathMap.context Γ A) (subTy A (PathMap.base Γ A)) (second Γ A) :=
  ((InjectiveFiber.genericSecondTerm hA).substitute (bodyTyped hA).weaken).convert
    (hA.subComp (InjectiveFiber.genericBaseSub hA) (bodyTyped hA).weaken)
def pathTyped : Tm (Ω := Ω) (PathMap.context Γ A)
    (identity (subTy A (PathMap.base Γ A)) (first Γ A) (second Γ A)) (genericPath Γ A) := by
  have ht := InjectiveFiber.genericBaseSub hA
  have hx0 := InjectiveFiber.genericFirstTerm hA
  have hy0 := InjectiveFiber.genericSecondTerm hA
  have hdup := pairwiseDuplicateDerivation hA
  have hQ := bodyTyped hA
  have bodyEq : Equal (Ω := Ω) (pairwiseBody Γ A)
      (identity (subTy A (InjectiveFiber.genericBase Γ A)) (InjectiveFiber.genericFirst Γ A) (InjectiveFiber.genericSecond Γ A)) :=
    Equal.identity (hA.subComp hA.weaken hdup.weaken) (.reflexive _) (.reflexive _)
  exact hQ.generic.convert ((Equal.subTy bodyEq (.reflexive _)).transitive
    ((hx0.identitySub hy0 hQ.weaken).transitive (Equal.identity (hA.subComp ht hQ.weaken) (.reflexive _) (.reflexive _))))

def firstAt : Equal (Ω := Ω) (subTm (first Γ A) (point Γ A x y p)) x :=
  ((InjectiveFiber.genericFirstTerm hA).subComp (bodyTyped hA).weaken (pointTyped hA hx hy hp)).transitive
    ((Equal.subTm (.reflexive _) (pointProjection hA hx hy hp)).transitive
      (pairwiseLeftValue hA hA.context.identity (hx.convert hA.subId.symmetric) (hy.convert hA.subId.symmetric)))
def secondAt : Equal (Ω := Ω) (subTm (second Γ A) (point Γ A x y p)) y :=
  ((InjectiveFiber.genericSecondTerm hA).subComp (bodyTyped hA).weaken (pointTyped hA hx hy hp)).transitive
    ((Equal.subTm (.reflexive _) (pointProjection hA hx hy hp)).transitive
      (pairwiseRightValue hA hA.context.identity (hx.convert hA.subId.symmetric) (hy.convert hA.subId.symmetric)))
def pathAt : Equal (Ω := Ω) (subTm (genericPath Γ A) (point Γ A x y p)) p :=
  (bodyTyped hA).variablePair (pairPointTyped hA hx hy) (pointProofTyped hA hx hy hp)
def typeAt {B : Expression V} (hB : Ty (Ω := Ω) Γ B) : Equal (Ω := Ω) (subTy (subTy B (PathMap.base Γ A)) (point Γ A x y p)) B :=
  (hB.subComp (baseTyped hA) (pointTyped hA hx hy hp)).transitive
    ((Equal.subTy (.reflexive _) (baseAt hA hx hy hp)).transitive hB.subId)

private def liftBaseCongr {g a s s' : Expression V} (hs : Equal (Ω := Ω) s s') :
    Equal (Ω := Ω) (Sigma.lift g a s) (Sigma.lift g a s') := by
  have hh := recipe (Sigma.lift (.var 0) (.var 1) (.var 2) : Expression (Fin 3)) ![g,a,s] ![g,a,s']
    (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases hs (fun i => nomatch i))))
  convert hh using 1
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

def functionAt : Equal (Ω := Ω)
    (subTm (subTm t (Sigma.lift (PathMap.context Γ A) A (PathMap.base Γ A)))
      (Sigma.lift Γ (subTy A (PathMap.base Γ A)) (point Γ A x y p))) t :=
  (ht.subComp (InjectiveFiber.liftSub hA (baseTyped hA))
    (InjectiveFiber.liftSub (hA.substitute (baseTyped hA)) (pointTyped hA hx hy hp))).transitive
    ((Equal.subTm (.reflexive _)
      ((liftComp (baseTyped hA) (pointTyped hA hx hy hp) hA).transitive
        ((liftBaseCongr (baseAt hA hx hy hp)).transitive (liftId hA)))).transitive ht.subId)

/-- Exact production action, specialized at arbitrary original-context endpoints and path. -/
def productionAt : Equal (Ω := Ω) (subTm (PathMap.action Γ A C t) (point Γ A x y p)) (ordinaryAp Γ A C x y p t) :=
  (ordinaryApSub (hC.substitute (baseTyped hA))
    (FiberNormalization.pulledMapType hA hC ht (baseTyped hA))
    (firstTyped hA) (pointTyped hA hx hy hp) (secondTyped hA) (pathTyped hA)).transitive
      (apCongr (.reflexive _) (typeAt hA hx hy hp hA) (typeAt hA hx hy hp hC)
        (firstAt hA hx hy hp) (secondAt hA hx hy hp) (pathAt hA hx hy hp) (functionAt hA ht hx hy hp))

def ordinaryApRefl (hC : Ty (Ω := Ω) Γ C)
    (ht : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) t) (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (ordinaryAp Γ A C x x (reflexivity A x) t) (reflexivity C (ordinaryApply Γ A x t)) := by
  let r : Rule Contextual.signature := {
    parameterCount := 5, hypotheses := 3,
    premise := ![Contextual.family (.var 0) (.var 2),
      Contextual.term (Contextual.extend (.var 0) (.var 1)) (Contextual.subTy (.var 2) (Contextual.weaken (.var 0) (.var 1))) (.var 3),
      Contextual.term (.var 0) (.var 1) (.var 4)],
    conclusion := .eq (Contextual.ordinaryAp (.var 0) (.var 1) (.var 2) (.var 4) (.var 4) (Contextual.reflexivity (.var 1) (.var 4)) (.var 3))
      (Contextual.reflexivity (.var 2) (Contextual.ordinaryApply (.var 0) (.var 1) (.var 4) (.var 3))) }
  have hh (i : Fin 3) : Derivation Contextual.theory (List.ofFn r.premise) (r.premise i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion := Contextual.PathGroupoid.ordinaryApRefl (hh 0) (hh 1) (hh 2)
  have h := retainRule (Ω := Ω) r d ![Γ,A,C,t,x]
    (Fin.cases (by convert hC using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl)
      (Fin.cases (by convert ht using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j)))
        (Fin.cases (by convert hx using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl) (fun i => nomatch i))))
  convert h using 1
  repeat' first | rfl | (change Atom.eq _ _ = Atom.eq _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

/-- The exact production action at a reflexive path computes to the original map's reflexivity. -/
def productionAtRefl : Equal (Ω := Ω)
    (subTm (PathMap.action Γ A C t) (point Γ A x x (reflexivity A x))) (reflexivity C (ordinaryApply Γ A x t)) :=
  (productionAt hA hC ht hx hx hx.reflexivity).transitive (ordinaryApRefl hC ht hx)

end SquareKit.Internal.DependentJudgments.Sigma.PathMapComparison
