import SquareKit.Internal.DependentJudgments.Sigma.FiberSquare
import SquareKit.Internal.DependentJudgments.Sigma.PathMapComparison

/-! A path in a map fiber determines a point in the fiber of its path action. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathEncoding
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B e x y p s : Expression V}
private def recipe {W : Type} (t : Expression W) (a b : W → Expression V)
    (h : ∀ w, Equal (Ω := Ω) (a w) (b w)) : Equal (Ω := Ω) (t.subst a) (t.subst b) := by
  induction t with
  | leaf w => exact h w
  | node op args ih => exact Derivation.congruence op ih

private def concatCongr {g a x x' y y' z z' p p' q q' : Expression V}
    (hx : Equal (Ω := Ω) x x') (hy : Equal (Ω := Ω) y y') (hz : Equal (Ω := Ω) z z')
    (hp : Equal (Ω := Ω) p p') (hq : Equal (Ω := Ω) q q') :
    Equal (Ω := Ω) (concat g a x y z p q) (concat g a x' y' z' p' q') := by
  have h := recipe (concat (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) : Expression (Fin 7))
    ![g,a,x,y,z,p,q] ![g,a,x',y',z',p',q']
    (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases hx (Fin.cases hy (Fin.cases hz (Fin.cases hp (Fin.cases hq (fun i => nomatch i))))))))
  convert h using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

private def rightUnit {a b q : Expression V} (ha : Tm (Ω := Ω) Γ B a) (hb : Tm (Ω := Ω) Γ B b)
    (hq : Tm (Ω := Ω) Γ (identity B a b) q) :
    Equal (Ω := Ω) (concat Γ B a b b q (reflexivity B b)) q := by
  let r : Rule Contextual.signature := {
    parameterCount := 5, hypotheses := 3,
    premise := ![Contextual.term (.var 0) (.var 1) (.var 2), Contextual.term (.var 0) (.var 1) (.var 3),
      Contextual.term (.var 0) (Contextual.identity (.var 1) (.var 2) (.var 3)) (.var 4)],
    conclusion := .eq (Contextual.concat (.var 0) (.var 1) (.var 2) (.var 3) (.var 3) (.var 4) (Contextual.reflexivity (.var 1) (.var 3))) (.var 4) }
  have hh (i : Fin 3) : Derivation Contextual.theory (List.ofFn r.premise) (r.premise i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have d := Contextual.Tm.concatReflRight (hh 0) (hh 1) (hh 2)
  have retained : Derivation Sigma.theory (List.ofFn (r.inl Sigma.extraSignature).premise) (r.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain d
  have out := Derivation.instantiateRule retained ![Γ,B,a,b,q]
    (Fin.cases (by convert ha using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl)
      (Fin.cases (by convert hb using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;> rfl)
        (Fin.cases (by convert hq using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext i; fin_cases i <;>
          (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))) (fun i => nomatch i))))
  convert out using 1
  change Atom.eq _ _ = Atom.eq _ _; congr 1
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

abbrev image (Γ A e x : Expression V) := ordinaryApply Γ A x e
abbrev body (Γ A B e y : Expression V) := FiberSquare.fiberBody Γ A B e (image Γ A e y)
abbrev fiber (Γ A B e y : Expression V) := sigma A (body Γ A B e y)
abbrev left (Γ A B e x y p : Expression V) := Sigma.pair Γ A (body Γ A B e y) x p
abbrev right (Γ A B e y : Expression V) := Sigma.pair Γ A (body Γ A B e y) y (reflexivity B (image Γ A e y))
abbrev source (Γ A B e x y p : Expression V) := identity (fiber Γ A B e y) (left Γ A B e x y p) (right Γ A B e y)
abbrev firstAction (Γ A B e x y p s : Expression V) := ordinaryAp Γ (fiber Γ A B e y) A
  (left Γ A B e x y p) (right Γ A B e y) s (FiberSquare.firstBody Γ A (body Γ A B e y))
abbrev secondAction (Γ A B e x y p s : Expression V) :=
  FiberSquare.fiberCoherenceExpression Γ A B e (image Γ A e y) (left Γ A B e x y p) (right Γ A B e y) s

variable (hB : Ty (Ω := Ω) Γ B)
  (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
  (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
  (hp : Tm (Ω := Ω) Γ (identity B (image Γ A e x) (image Γ A e y)) p)

def imageTyped {z : Expression V} (hz : Tm (Ω := Ω) Γ A z) : Tm (Ω := Ω) Γ B (image Γ A e z) :=
  (he.substitute hz.section).convert (hB.weakenSection hz)
def bodyTyped : Ty (Ω := Ω) (extend Γ A) (body Γ A B e y) := FiberSquare.fiberBodyTyped hx.family he (imageTyped hB he hy)
def bodyAt {z : Expression V} (hz : Tm (Ω := Ω) Γ A z) :
    Equal (Ω := Ω) (subTy (body Γ A B e y) (sectionSub Γ A z)) (identity B (image Γ A e z) (image Γ A e y)) :=
  (he.identitySub ((imageTyped hB he hy).substitute hx.family.weaken) hz.section).transitive
    (Equal.identity (hB.weakenSection hz) (.reflexive _) ((imageTyped hB he hy).weakenSection hz))
def leftTyped : Tm (Ω := Ω) Γ (fiber Γ A B e y) (left Γ A B e x y p) :=
  Tm.pair hx.family (bodyTyped hB he hx hy) hx (hp.convert (bodyAt hB he hx hy hx).symmetric)
def rightTyped : Tm (Ω := Ω) Γ (fiber Γ A B e y) (right Γ A B e y) :=
  Tm.pair hx.family (bodyTyped hB he hx hy) hy ((imageTyped hB he hy).reflexivity.convert (bodyAt hB he hx hy hy).symmetric)

def firstLeft : Equal (Ω := Ω)
    (ordinaryApply Γ (fiber Γ A B e y) (left Γ A B e x y p) (FiberSquare.firstBody Γ A (body Γ A B e y))) x :=
  (FiberSquare.firstBodyAt hx.family (bodyTyped hB he hx hy) (leftTyped hB he hx hy hp)).transitive
    (sigmaFirstPair hx.family (bodyTyped hB he hx hy) hx (hp.convert (bodyAt hB he hx hy hx).symmetric))
def firstRight : Equal (Ω := Ω)
    (ordinaryApply Γ (fiber Γ A B e y) (right Γ A B e y) (FiberSquare.firstBody Γ A (body Γ A B e y))) y :=
  (FiberSquare.firstBodyAt hx.family (bodyTyped hB he hx hy) (rightTyped hB he hx hy)).transitive
    (sigmaFirstPair hx.family (bodyTyped hB he hx hy) hy ((imageTyped hB he hy).reflexivity.convert (bodyAt hB he hx hy hy).symmetric))
def secondLeft : Equal (Ω := Ω)
    (ordinaryApply Γ (fiber Γ A B e y) (left Γ A B e x y p) (FiberSquare.secondBody Γ A (body Γ A B e y))) p :=
  (FiberSquare.secondBodyAt hx.family (bodyTyped hB he hx hy) (leftTyped hB he hx hy hp)).transitive
    (sigmaSecondPair hx.family (bodyTyped hB he hx hy) hx (hp.convert (bodyAt hB he hx hy hx).symmetric))
def secondRight : Equal (Ω := Ω)
    (ordinaryApply Γ (fiber Γ A B e y) (right Γ A B e y) (FiberSquare.secondBody Γ A (body Γ A B e y))) (reflexivity B (image Γ A e y)) :=
  (FiberSquare.secondBodyAt hx.family (bodyTyped hB he hx hy) (rightTyped hB he hx hy)).transitive
    (sigmaSecondPair hx.family (bodyTyped hB he hx hy) hy ((imageTyped hB he hy).reflexivity.convert (bodyAt hB he hx hy hy).symmetric))

variable (hs : Tm (Ω := Ω) Γ (source Γ A B e x y p) s)
def firstActionTyped : Tm (Ω := Ω) Γ (identity A x y) (firstAction Γ A B e x y p s) :=
  (Tm.ordinaryAp hx.family (FiberSquare.firstBodyTyped hx.family (bodyTyped hB he hx hy))
    (leftTyped hB he hx hy hp) (rightTyped hB he hx hy) hs).convert
    (Equal.identity (.reflexive _) (firstLeft hB he hx hy hp) (firstRight hB he hx hy))

def secondActionTyped : Tm (Ω := Ω) Γ
    (identity (identity B (image Γ A e x) (image Γ A e y))
      (ordinaryAp Γ A B x y (firstAction Γ A B e x y p s) e) p) (secondAction Γ A B e x y p s) := by
  have sq := FiberSquare.fiberCoherence hx.family hB he (imageTyped hB he hy)
    (leftTyped hB he hx hy hp) (rightTyped hB he hx hy) hs
  have hl := firstLeft hB he hx hy hp
  have hr := firstRight hB he hx hy
  have imageL := Equal.subTm (.reflexive e) (Equal.pairSub (.reflexive A) (.reflexive (identitySub Γ)) hl)
  have imageR := Equal.subTm (.reflexive e) (Equal.pairSub (.reflexive A) (.reflexive (identitySub Γ)) hr)
  have hap := PathMapComparison.apCongr (.reflexive Γ) (.reflexive A) (.reflexive B) hl hr
    (.reflexive (firstAction Γ A B e x y p s)) (.reflexive e)
  have hcat := (concatCongr imageL imageR (.reflexive (image Γ A e y)) hap (secondRight hB he hx hy)).transitive
    (rightUnit (imageTyped hB he hx) (imageTyped hB he hy) (Tm.ordinaryAp hB he hx hy (firstActionTyped hB he hx hy hp hs)))
  exact sq.convert (Equal.identity (Equal.identity (.reflexive B) imageL (.reflexive (image Γ A e y))) hcat (secondLeft hB he hx hy hp))

/-- The coherence witness targets the actual selected production action at the decoded path. -/
def secondActionProductionTyped : Tm (Ω := Ω) Γ
    (identity (identity B (image Γ A e x) (image Γ A e y))
      (subTm (PathMap.action Γ A B e) (PathMapComparison.point Γ A x y (firstAction Γ A B e x y p s))) p)
      (secondAction Γ A B e x y p s) :=
  (secondActionTyped hB he hx hy hp hs).convert (Equal.identity (.reflexive _)
    (PathMapComparison.productionAt hx.family hB he hx hy (firstActionTyped hB he hx hy hp hs)).symmetric (.reflexive _))


abbrev domainPath (A x y : Expression V) := identity A x y
abbrev imagePath (Γ A B e x y : Expression V) := identity B (image Γ A e x) (image Γ A e y)
abbrev actionBody (Γ A B e x y : Expression V) :=
  let Q := domainPath A x y
  let w := weaken Γ Q
  ordinaryAp (extend Γ Q) (subTy A w) (subTy B w) (subTm x w) (subTm y w)
    (generic Γ Q) (subTm e (Sigma.lift (extend Γ Q) A w))
abbrev targetBody (Γ A B e x y p : Expression V) :=
  identity (subTy (imagePath Γ A B e x y) (weaken Γ (domainPath A x y)))
    (actionBody Γ A B e x y) (subTm p (weaken Γ (domainPath A x y)))
abbrev target (Γ A B e x y p : Expression V) := sigma (domainPath A x y) (targetBody Γ A B e x y p)

private def applySub {Δ σ z : Expression V} (hz : Tm (Ω := Ω) Γ A z) (hσ : Sub (Ω := Ω) Δ Γ σ) :
    Equal (Ω := Ω) (subTm (image Γ A e z) σ)
      (ordinaryApply Δ (subTy A σ) (subTm z σ) (subTm e (Sigma.lift Δ A σ))) := by
  have h1 : Equal (Ω := Ω) (subTm (image Γ A e z) σ)
      (InjectiveFiber.applyAt A e σ (subTm z σ)) :=
    (he.subComp hz.section hσ).transitive
      (Equal.subTm (.reflexive _) ((hz.family.pairComp hz.family.context.identity
        (hz.convert hz.family.subId.symmetric) hσ).transitive
          (Equal.pairSub (.reflexive _) hσ.idLeft (.reflexive _))))
  have h2 : Equal (Ω := Ω)
      (ordinaryApply Δ (subTy A σ) (subTm z σ) (subTm e (Sigma.lift Δ A σ)))
      (InjectiveFiber.applyAt A e σ (subTm z σ)) :=
    (he.subComp (InjectiveFiber.liftSub hz.family hσ) (hz.substitute hσ).section).transitive
      (Equal.subTm (.reflexive _) (InjectiveFiber.liftSection hz.family hσ (hz.substitute hσ)))
  exact h1.transitive h2.symmetric

def actionBodyTyped : Tm (Ω := Ω) (extend Γ (domainPath A x y))
    (subTy (imagePath Γ A B e x y) (weaken Γ (domainPath A x y))) (actionBody Γ A B e x y) := by
  have hQ := hx.identity hy
  have hw := hQ.weaken
  have hq := hQ.generic.convert (hx.identitySub hy hw)
  have out := Tm.ordinaryAp (hB.substitute hw) (FiberNormalization.pulledMapType hx.family hB he hw)
    (hx.substitute hw) (hy.substitute hw) hq
  exact out.convert ((Equal.identity (.reflexive _) (applySub he hx hw).symmetric (applySub he hy hw).symmetric).transitive
    ((imageTyped hB he hx).identitySub (imageTyped hB he hy) hw).symmetric)

def targetBodyTyped : Ty (Ω := Ω) (extend Γ (domainPath A x y)) (targetBody Γ A B e x y p) :=
  (actionBodyTyped hB he hx hy).identity (hp.substitute (hx.identity hy).weaken)

def targetTyped : Ty (Ω := Ω) Γ (target Γ A B e x y p) :=
  (hx.identity hy).sigma (targetBodyTyped hB he hx hy hp)

private def liftCongr {g a σ τ : Expression V} (h : Equal (Ω := Ω) σ τ) :
    Equal (Ω := Ω) (Sigma.lift g a σ) (Sigma.lift g a τ) := by
  have out := recipe (Sigma.lift (.var 0) (.var 1) (.var 2) : Expression (Fin 3)) ![g,a,σ] ![g,a,τ]
    (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases h (fun i => nomatch i))))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

variable {q : Expression V} (hq : Tm (Ω := Ω) Γ (domainPath A x y) q)
def actionBodyAt : Equal (Ω := Ω)
    (subTm (actionBody Γ A B e x y) (sectionSub Γ (domainPath A x y) q)) (ordinaryAp Γ A B x y q e) := by
  have hQ := hx.identity hy
  have hw := hQ.weaken
  have hqp := hQ.generic.convert (hx.identitySub hy hw)
  have hl := InjectiveFiber.liftSub hx.family hw
  have hl' := InjectiveFiber.liftSub (hx.family.substitute hw) hq.section
  have hfun : Equal (Ω := Ω)
      (subTm (subTm e (Sigma.lift (extend Γ (domainPath A x y)) A (weaken Γ (domainPath A x y))))
        (Sigma.lift Γ (subTy A (weaken Γ (domainPath A x y))) (sectionSub Γ (domainPath A x y) q))) e :=
    (he.subComp hl hl').transitive ((Equal.subTm (.reflexive e)
      ((PathMapComparison.liftComp hw hq.section hx.family).transitive
        ((liftCongr hq.sectionWeaken).transitive (PathMapComparison.liftId hx.family)))).transitive he.subId)
  have out := PathMapComparison.ordinaryApSub (hB.substitute hw)
    (FiberNormalization.pulledMapType hx.family hB he hw) (hx.substitute hw) hq.section (hy.substitute hw) hqp
  exact out.transitive (PathMapComparison.apCongr (.reflexive _) (hx.family.weakenSection hq) (hB.weakenSection hq)
    (hx.weakenSection hq) (hy.weakenSection hq) hq.sectionGeneric hfun)

/-- The target fiber body specializes to the original map's chosen ordinary action. -/
def targetBodyAt : Equal (Ω := Ω)
    (subTy (targetBody Γ A B e x y p) (sectionSub Γ (domainPath A x y) q))
    (identity (imagePath Γ A B e x y) (ordinaryAp Γ A B x y q e) p) :=
  ((actionBodyTyped hB he hx hy).identitySub (hp.substitute (hx.identity hy).weaken) hq.section).transitive
    (Equal.identity (hp.family.weakenSection hq) (actionBodyAt hB he hx hy hq) (hp.weakenSection hq))

/-- Exact comparison to the selected production action, not an unspecified path map. -/
def targetBodyAtProduction : Equal (Ω := Ω)
    (subTy (targetBody Γ A B e x y p) (sectionSub Γ (domainPath A x y) q))
    (identity (imagePath Γ A B e x y) (subTm (PathMap.action Γ A B e) (PathMapComparison.point Γ A x y q)) p) :=
  (targetBodyAt hB he hx hy hp hq).transitive (Equal.identity (.reflexive _)
    (PathMapComparison.productionAt hx.family hB he hx hy hq).symmetric (.reflexive _))

abbrev encode (Γ A B e x y p s : Expression V) :=
  Sigma.pair Γ (domainPath A x y) (targetBody Γ A B e x y p)
    (firstAction Γ A B e x y p s) (secondAction Γ A B e x y p s)

/-- Actual E map from paths in the canonical fiber to the path-action fiber K. -/
def encodeTyped : Tm (Ω := Ω) Γ (target Γ A B e x y p) (encode Γ A B e x y p s) :=
  Tm.pair (hx.identity hy) (targetBodyTyped hB he hx hy hp)
    (firstActionTyped hB he hx hy hp hs)
    ((secondActionProductionTyped hB he hx hy hp hs).convert
      (targetBodyAtProduction hB he hx hy hp (firstActionTyped hB he hx hy hp hs)).symmetric)

/-- The constructed pair retains the exact first-projection action used by D recovery. -/
def encodeFirst : Equal (Ω := Ω)
    (sigmaFirst Γ (domainPath A x y) (targetBody Γ A B e x y p) (encode Γ A B e x y p s))
    (firstAction Γ A B e x y p s) :=
  sigmaFirstPair (hx.identity hy) (targetBodyTyped hB he hx hy hp)
    (firstActionTyped hB he hx hy hp hs)
    ((secondActionProductionTyped hB he hx hy hp hs).convert
      (targetBodyAtProduction hB he hx hy hp (firstActionTyped hB he hx hy hp hs)).symmetric)


abbrev reflexiveInput (Γ A B e x : Expression V) := reflexivity (fiber Γ A B e x) (right Γ A B e x)
abbrev reflexiveImage (Γ A B e x : Expression V) := reflexivity B (image Γ A e x)

/-- The first coordinate of E at the literal reflexive fiber path computes to refl. -/
def firstActionRefl : Equal (Ω := Ω)
    (firstAction Γ A B e x x (reflexiveImage Γ A B e x) (reflexiveInput Γ A B e x)) (reflexivity A x) :=
  (PathMapComparison.ordinaryApRefl hx.family
    (FiberSquare.firstBodyTyped hx.family (bodyTyped hB he hx hx)) (rightTyped hB he hx hx)).transitive
      (Derivation.congruence (T := Sigma.theory) (.inl (.inr .reflexivity))
        (Fin.cases (.reflexive A) (Fin.cases (firstRight hB he hx hx) (fun i => nomatch i))))

/-- The retained source J branch; its type conversions do not change this term. -/
abbrev reflexiveBranch (Γ A B e x : Expression V) :=
  ((Contextual.FiberSquare.branch (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
    (.var 7) (.var 8) (.var 9) (.var 10)).inl Sigma.extraSignature).subst
      (FiberSquare.fiberArgs Γ A B e (image Γ A e x) (right Γ A B e x) (right Γ A B e x) (reflexiveInput Γ A B e x))

/-- The second coordinate computes to the original left-unit J branch. -/
def secondActionRefl : Equal (Ω := Ω)
    (secondAction Γ A B e x x (reflexiveImage Γ A B e x) (reflexiveInput Γ A B e x))
    (reflexiveBranch Γ A B e x) := by
  have hu := rightTyped hB he hx hx
  have out := FiberSquare.fiberSquareBeta hx.family hB he (imageTyped hB he hx) hu hu hu.reflexivity
  convert out using 1
  change Atom.eq _ _ = Atom.eq _ _; congr 1
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

end SquareKit.Internal.DependentJudgments.Sigma.FiberPathEncoding
