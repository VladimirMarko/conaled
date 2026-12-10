import SquareKit.Internal.DependentJudgments.Proposition.Contractibility
import SquareKit.Internal.DependentJudgments.Sigma.PathMap

/-! Uniform equivalence and embedding families, built from contractible fibers. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition.Embedding
open GuardedTheory SquareKit.Internal.DependentJudgments.Proposition.Pairwise
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A C e t : Expression V}

private abbrev liftRule (r : Rule Sigma.signature) : Rule Proposition.signature :=
  (((r.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
private abbrev liftExpression {W : Type} (t : Sigma.Expression W) : Expression W :=
  (((t.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
private def fromSigma (r : Rule Sigma.signature)
    (d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Expression V)
    (hs : ∀ i, Derivation theory Ω (((liftRule r).premise i).subst ρ)) :
    Derivation theory Ω ((liftRule r).conclusion.subst ρ) := by
  have retained : Derivation theory (List.ofFn (liftRule r).premise) (liftRule r).conclusion := by
    simpa only [liftRule, Rule.inl, List.map_ofFn, Function.comp_def] using
      ((((d.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule)
  exact Derivation.instantiateRule retained ρ hs

private abbrev sourceGraph {W : Type} (Γ A C e : Sigma.Expression W) :=
  Sigma.InjectiveFiber.fiber (Sigma.extend Γ C) (Sigma.subTy A (Sigma.weaken Γ C)) (Sigma.subTy C (Sigma.weaken Γ C))
    (Sigma.subTm e (Sigma.lift (Sigma.extend Γ C) A (Sigma.weaken Γ C))) (Sigma.generic Γ C)
private abbrev sourceGraphBody {W : Type} (Γ A C e : Sigma.Expression W) :=
  Sigma.InjectiveFiber.fiberBody (Sigma.extend Γ C) (Sigma.subTy A (Sigma.weaken Γ C)) (Sigma.subTy C (Sigma.weaken Γ C))
    (Sigma.subTm e (Sigma.lift (Sigma.extend Γ C) A (Sigma.weaken Γ C))) (Sigma.generic Γ C)
private abbrev sourceGraphFirst {W : Type} (Γ A C e z : Sigma.Expression W) :=
  Sigma.sigmaFirst (Sigma.extend Γ C) (Sigma.subTy A (Sigma.weaken Γ C)) (sourceGraphBody Γ A C e) z

abbrev graph (Γ A C e : Expression V) :=
  (liftExpression (sourceGraph (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e]
abbrev graphFirst (Γ A C e z : Expression V) :=
  (liftExpression (sourceGraphFirst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))).subst ![Γ,A,C,e,z]

private abbrev mapPremises : Fin 3 → Sigma.Judgment (Fin 4) :=
  ![Sigma.family (.var 0) (.var 1), Sigma.family (.var 0) (.var 2),
    Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3)]

private def sourceGraphType {W : Type} {Ξ : List (Sigma.Judgment W)} {G X Y f : Sigma.Expression W}
    (hX : Sigma.Ty (Ω := Ξ) G X) (hY : Sigma.Ty (Ω := Ξ) G Y)
    (hf : Sigma.Tm (Ω := Ξ) (Sigma.extend G X) (Sigma.subTy Y (Sigma.weaken G X)) f) :
    Sigma.Ty (Ω := Ξ) (Sigma.extend G Y) (sourceGraph G X Y f) :=
  (hX.substitute hY.weaken).sigma
    (Sigma.InjectiveFiber.fiberBodyType (hX.substitute hY.weaken) (hY.substitute hY.weaken)
      (Sigma.FiberNormalization.pulledMapType hX hY hf hY.weaken) hY.generic)

local macro "normalizeEmbeddingSyntax" : tactic =>
  `(tactic| (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))))

def graphType (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e) :
    Ty (Ω := Ω) (Syntax.extend Γ C) (graph Γ A C e) := by
  let r : Rule Sigma.signature := {
    parameterCount := 4, hypotheses := 3, premise := mapPremises,
    conclusion := Sigma.family (Sigma.extend (.var 0) (.var 2)) (sourceGraph (.var 0) (.var 1) (.var 2) (.var 3)) }
  have d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    sourceGraphType (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩))
  have h := fromSigma (Ω := Ω) r d ![Γ,A,C,e]
    (Fin.cases (by convert hA using 1; normalizeEmbeddingSyntax)
      (Fin.cases (by convert hC using 1; normalizeEmbeddingSyntax)
        (Fin.cases (by convert he using 1; normalizeEmbeddingSyntax) (fun i => nomatch i))))
  convert h using 1
  normalizeEmbeddingSyntax

private def graphFirstTyped {z : Expression V} (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e)
    (hz : Tm (Ω := Ω) (Syntax.extend Γ C) (graph Γ A C e) z) :
    Tm (Ω := Ω) (Syntax.extend Γ C) (Syntax.subTy A (Syntax.weaken Γ C)) (graphFirst Γ A C e z) := by
  let r : Rule Sigma.signature := {
    parameterCount := 5, hypotheses := 4,
    premise := ![Sigma.family (.var 0) (.var 1), Sigma.family (.var 0) (.var 2),
      Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3),
      Sigma.term (Sigma.extend (.var 0) (.var 2)) (sourceGraph (.var 0) (.var 1) (.var 2) (.var 3)) (.var 4)],
    conclusion := Sigma.term (Sigma.extend (.var 0) (.var 2)) (Sigma.subTy (.var 1) (Sigma.weaken (.var 0) (.var 2)))
      (sourceGraphFirst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) }
  have hX : Sigma.Ty (Ω := List.ofFn r.premise) (.var 0) (.var 1) := .hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)
  have hY : Sigma.Ty (Ω := List.ofFn r.premise) (.var 0) (.var 2) := .hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩)
  have hf : Sigma.Tm (Ω := List.ofFn r.premise) (Sigma.extend (.var 0) (.var 1))
      (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3) := .hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩)
  have d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    Sigma.Tm.sigmaFirst (hX.substitute hY.weaken)
      (Sigma.InjectiveFiber.fiberBodyType (hX.substitute hY.weaken) (hY.substitute hY.weaken)
        (Sigma.FiberNormalization.pulledMapType hX hY hf hY.weaken) hY.generic)
      (.hypothesis (List.mem_ofFn.mpr ⟨3,rfl⟩))
  have h := fromSigma (Ω := Ω) r d ![Γ,A,C,e,z]
    (Fin.cases (by convert hA using 1; normalizeEmbeddingSyntax)
      (Fin.cases (by convert hC using 1; normalizeEmbeddingSyntax)
        (Fin.cases (by convert he using 1; normalizeEmbeddingSyntax)
          (Fin.cases (by convert hz using 1; normalizeEmbeddingSyntax) (fun i => nomatch i)))))
  convert h using 1
  normalizeEmbeddingSyntax

abbrev isEquiv (Γ A C e : Expression V) :=
  Syntax.pi C (Contractibility.isContr (Syntax.extend Γ C) (graph Γ A C e))

def isEquivType (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e) :
    Ty (Ω := Ω) Γ (isEquiv Γ A C e) :=
  hC.pi (Contractibility.isContrType (graphType hA hC he))

abbrev inverse (Γ A C e t : Expression V) :=
  graphFirst Γ A C e
    (Contractibility.first (Syntax.extend Γ C) (graph Γ A C e)
      (Contractibility.contraction (Syntax.extend Γ C) (graph Γ A C e))
      (Syntax.unlam C (Contractibility.isContr (Syntax.extend Γ C) (graph Γ A C e)) t))

/-- Projection of the center of each contractible fiber supplies the actual inverse data. -/
def inverseTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e)
    (ht : Tm (Ω := Ω) Γ (isEquiv Γ A C e) t) :
    Tm (Ω := Ω) (Syntax.extend Γ C) (Syntax.subTy A (Syntax.weaken Γ C)) (inverse Γ A C e t) :=
  graphFirstTyped hA hC he
    (Contractibility.center (graphType hA hC he)
      (Pairwise.Tm.unlam hC (Contractibility.isContrType (graphType hA hC he)) ht))


abbrev imageRelation (Γ A C e : Expression V) :=
  (liftExpression (Sigma.InjectiveFiber.imageRelation (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e]
abbrev pathAction (Γ A C e : Expression V) :=
  (liftExpression (Sigma.PathMap.action (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e]

def imageType (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e) :
    Ty (Ω := Ω) (Syntax.pairwiseContext Γ A) (imageRelation Γ A C e) := by
  let r : Rule Sigma.signature := {
    parameterCount := 4, hypotheses := 3,
    premise := ![Sigma.family (.var 0) (.var 1), Sigma.family (.var 0) (.var 2),
      Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3)],
    conclusion := Sigma.family (Sigma.pairwiseContext (.var 0) (.var 1))
      (Sigma.InjectiveFiber.imageRelation (.var 0) (.var 1) (.var 2) (.var 3)) }
  have cert : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    Sigma.InjectiveFiber.imageRelationType (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩))
  have out := fromSigma (Ω := Ω) r cert ![Γ,A,C,e]
    (Fin.cases (by convert hA using 1; normalizeEmbeddingSyntax)
      (Fin.cases (by convert hC using 1; normalizeEmbeddingSyntax)
        (Fin.cases (by convert he using 1; normalizeEmbeddingSyntax) (fun i => nomatch i))))
  convert out using 1; normalizeEmbeddingSyntax

def pathActionTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e) :
    Tm (Ω := Ω) (Syntax.extend (Syntax.pairwiseContext Γ A) (Syntax.body Γ A))
      (Syntax.subTy (imageRelation Γ A C e) (Syntax.weaken (Syntax.pairwiseContext Γ A) (Syntax.body Γ A)))
      (pathAction Γ A C e) := by
  let r : Rule Sigma.signature := {
    parameterCount := 4, hypotheses := 3,
    premise := ![Sigma.family (.var 0) (.var 1), Sigma.family (.var 0) (.var 2),
      Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3)],
    conclusion := Sigma.term (Sigma.PathMap.context (.var 0) (.var 1))
      (Sigma.subTy (Sigma.InjectiveFiber.imageRelation (.var 0) (.var 1) (.var 2) (.var 3))
        (Sigma.weaken (Sigma.pairwiseContext (.var 0) (.var 1)) (Sigma.pairwiseBody (.var 0) (.var 1))))
      (Sigma.PathMap.action (.var 0) (.var 1) (.var 2) (.var 3)) }
  have cert : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    Sigma.PathMap.actionTyped (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩))
  have out := fromSigma (Ω := Ω) r cert ![Γ,A,C,e]
    (Fin.cases (by convert hA using 1; normalizeEmbeddingSyntax)
      (Fin.cases (by convert hC using 1; normalizeEmbeddingSyntax)
        (Fin.cases (by convert he using 1; normalizeEmbeddingSyntax) (fun i => nomatch i))))
  convert out using 1; normalizeEmbeddingSyntax

/-- The original embedding contract: every ordinary path-action map is an equivalence. -/
abbrev isEmbedding (Γ A C e : Expression V) :=
  Syntax.pi A (Syntax.pi (Syntax.duplicate Γ A)
    (isEquiv (Syntax.pairwiseContext Γ A) (Syntax.body Γ A)
      (imageRelation Γ A C e) (pathAction Γ A C e)))

def isEmbeddingType (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e) :
    Ty (Ω := Ω) Γ (isEmbedding Γ A C e) :=
  hA.pi (hA.duplicate.pi (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he)))

abbrev openEmbedding (Γ A C e t : Expression V) :=
  Syntax.unlam (Syntax.duplicate Γ A)
    (isEquiv (Syntax.pairwiseContext Γ A) (Syntax.body Γ A) (imageRelation Γ A C e) (pathAction Γ A C e))
    (Syntax.unlam A (Syntax.pi (Syntax.duplicate Γ A)
      (isEquiv (Syntax.pairwiseContext Γ A) (Syntax.body Γ A) (imageRelation Γ A C e) (pathAction Γ A C e))) t)

abbrev injection (Γ A C e t : Expression V) :=
  inverse (Syntax.pairwiseContext Γ A) (Syntax.body Γ A) (imageRelation Γ A C e)
    (pathAction Γ A C e) (openEmbedding Γ A C e t)

/-- Uniform open injectivity, obtained by projecting the chosen path-fiber centers. -/
def toInjectivityTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e)
    (ht : Tm (Ω := Ω) Γ (isEmbedding Γ A C e) t) :
    Tm (Ω := Ω) (Syntax.extend (Syntax.pairwiseContext Γ A) (imageRelation Γ A C e))
      (Syntax.subTy (Syntax.body Γ A) (Syntax.weaken (Syntax.pairwiseContext Γ A) (imageRelation Γ A C e)))
      (injection Γ A C e t) :=
  inverseTyped hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he)
    (Pairwise.Tm.unlam hA.duplicate
      (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he))
      (Pairwise.Tm.unlam hA
        (hA.duplicate.pi (isEquivType hA.pairwiseBody (imageType hA hC he) (pathActionTyped hA hC he))) ht))

/-! Closing uniform injectivity retains both judgmental opening laws. -/
namespace Closed

private def weakenType {G B R : Expression V} (hB : Ty (Ω := Ω) G B) (hR : Ty (Ω := Ω) G R) :
    Ty (Ω := Ω) (Syntax.extend G R) (Syntax.subTy B (Syntax.weaken G R)) := by
  let r : Rule Sigma.signature := {
    parameterCount := 3, hypotheses := 2,
    premise := ![Sigma.family (.var 0) (.var 1), Sigma.family (.var 0) (.var 2)],
    conclusion := Sigma.family (Sigma.extend (.var 0) (.var 2)) (Sigma.subTy (.var 1) (Sigma.weaken (.var 0) (.var 2))) }
  have hb : Sigma.Ty (Ω := List.ofFn r.premise) (.var 0) (.var 1) := .hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)
  have hr : Sigma.Ty (Ω := List.ofFn r.premise) (.var 0) (.var 2) := .hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩)
  have out := fromSigma (Ω := Ω) r (hb.substitute hr.weaken) ![G,B,R]
    (Fin.cases (by convert hB using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
      (Fin.cases (by convert hR using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl) (fun i => nomatch i)))
  convert out using 1
  change Atom.pred _ _ = Atom.pred _ _
  congr 1
  funext j
  fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k))

abbrev openContext (Γ A C e : Expression V) := Syntax.extend (Syntax.pairwiseContext Γ A) (imageRelation Γ A C e)
abbrev openBody (Γ A C e : Expression V) := Syntax.subTy (Syntax.body Γ A) (Syntax.weaken (Syntax.pairwiseContext Γ A) (imageRelation Γ A C e))
private abbrev inner (Γ A C e : Expression V) := Syntax.pi (imageRelation Γ A C e) (openBody Γ A C e)
private abbrev middle (Γ A C e : Expression V) := Syntax.pi (Syntax.duplicate Γ A) (inner Γ A C e)
abbrev injectivityType (Γ A C e : Expression V) := Syntax.pi A (middle Γ A C e)
abbrev closeInjection (Γ A C e d : Expression V) :=
  Syntax.lam A (middle Γ A C e) (Syntax.lam (Syntax.duplicate Γ A) (inner Γ A C e)
    (Syntax.lam (imageRelation Γ A C e) (openBody Γ A C e) d))
abbrev openInjection (Γ A C e f : Expression V) :=
  Syntax.unlam (imageRelation Γ A C e) (openBody Γ A C e)
    (Syntax.unlam (Syntax.duplicate Γ A) (inner Γ A C e) (Syntax.unlam A (middle Γ A C e) f))
variable (hA : Ty (Ω := Ω) Γ A) (hR : Ty (Ω := Ω) (Syntax.pairwiseContext Γ A) (imageRelation Γ A C e))
private def openBodyType : Ty (Ω := Ω) (openContext Γ A C e) (openBody Γ A C e) := weakenType hA.pairwiseBody hR
private def innerType : Ty (Ω := Ω) (Syntax.pairwiseContext Γ A) (inner Γ A C e) := hR.pi (openBodyType hA hR)
private def middleType : Ty (Ω := Ω) (Syntax.extend Γ A) (middle Γ A C e) := hA.duplicate.pi (innerType hA hR)
def injectivityTypeTyped : Ty (Ω := Ω) Γ (injectivityType Γ A C e) := hA.pi (middleType hA hR)
def closeTyped (hd : Tm (Ω := Ω) (openContext Γ A C e) (openBody Γ A C e) d) :
    Tm (Ω := Ω) Γ (injectivityType Γ A C e) (closeInjection Γ A C e d) :=
  Tm.lam hA (middleType hA hR) (Tm.lam hA.duplicate (innerType hA hR) (Tm.lam hR (openBodyType hA hR) hd))
def openTyped (hf : Tm (Ω := Ω) Γ (injectivityType Γ A C e) f) :
    Tm (Ω := Ω) (openContext Γ A C e) (openBody Γ A C e) (openInjection Γ A C e f) :=
  Tm.unlam hR (openBodyType hA hR) (Tm.unlam hA.duplicate (innerType hA hR) (Tm.unlam hA (middleType hA hR) hf))
def openClose (hd : Tm (Ω := Ω) (openContext Γ A C e) (openBody Γ A C e) d) :
    Equal (Ω := Ω) (openInjection Γ A C e (closeInjection Γ A C e d)) d :=
  (Equal.unlam (Equal.unlam (Tm.beta hA (middleType hA hR)
    (Tm.lam hA.duplicate (innerType hA hR) (Tm.lam hR (openBodyType hA hR) hd))))).transitive
    ((Equal.unlam (Tm.beta hA.duplicate (innerType hA hR) (Tm.lam hR (openBodyType hA hR) hd))).transitive
      (Tm.beta hR (openBodyType hA hR) hd))
def closeOpen (hf : Tm (Ω := Ω) Γ (injectivityType Γ A C e) f) :
    Equal (Ω := Ω) (closeInjection Γ A C e (openInjection Γ A C e f)) f :=
  (Equal.lam (Equal.lam (Tm.eta hR (openBodyType hA hR)
    (Tm.unlam hA.duplicate (innerType hA hR) (Tm.unlam hA (middleType hA hR) hf))))).transitive
    ((Equal.lam (Tm.eta hA.duplicate (innerType hA hR) (Tm.unlam hA (middleType hA hR) hf))).transitive
      (Tm.eta hA (middleType hA hR) hf))

def embeddingToClosed (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Syntax.extend Γ A) (Syntax.subTy C (Syntax.weaken Γ A)) e)
    (hf : Tm (Ω := Ω) Γ (isEmbedding Γ A C e) f) :
    Tm (Ω := Ω) Γ (injectivityType Γ A C e) (closeInjection Γ A C e (injection Γ A C e f)) :=
  closeTyped hA (imageType hA hC he) (toInjectivityTyped hA hC he hf)

end Closed

end SquareKit.Internal.DependentJudgments.Proposition.Embedding
