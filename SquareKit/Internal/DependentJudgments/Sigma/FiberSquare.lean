import SquareKit.Internal.DependentJudgments.FiberSquareSource
import SquareKit.Internal.DependentJudgments.Sigma.PairPaths

/-! The homotopy square for the two projections of a map fiber. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberSquare
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B F e b u v s : Expression V}
abbrev firstSub (Γ A F : Expression V) := comp (weaken (extend Γ A) F) (Sigma.unpack A F)
abbrev firstBody (Γ A F : Expression V) := subTm (generic Γ A) (firstSub Γ A F)
abbrev secondBody (Γ A F : Expression V) := subTm (generic (extend Γ A) F) (Sigma.unpack A F)

variable (hA : Ty (Ω := Ω) Γ A) (hF : Ty (Ω := Ω) (extend Γ A) F)
def firstSubTyped : Sub (Ω := Ω) (extend Γ (Sigma.sigma A F)) (extend Γ A) (firstSub Γ A F) :=
  hF.weaken.comp (hA.unpack hF)
def firstBase : Equal (Ω := Ω) (comp (weaken Γ A) (firstSub Γ A F)) (weaken Γ (Sigma.sigma A F)) :=
  (hA.weaken.assoc hF.weaken (hA.unpack hF)).symmetric.transitive (hA.unpackOver hF)
def firstBodyTyped : Tm (Ω := Ω) (extend Γ (Sigma.sigma A F)) (subTy A (weaken Γ (Sigma.sigma A F))) (firstBody Γ A F) :=
  (hA.generic.substitute (firstSubTyped hA hF)).convert
    ((hA.subComp hA.weaken (firstSubTyped hA hF)).transitive (Equal.subTy (.reflexive _) (firstBase hA hF)))
def firstFactor : Equal (Ω := Ω) (pairSub A (weaken Γ (Sigma.sigma A F)) (firstBody Γ A F)) (firstSub Γ A F) :=
  (Equal.pairSub (.reflexive _) (firstBase hA hF).symmetric (.reflexive _)).transitive (hA.pairEta (firstSubTyped hA hF))
def secondBodyTyped : Tm (Ω := Ω) (extend Γ (Sigma.sigma A F)) (subTy F (firstSub Γ A F)) (secondBody Γ A F) :=
  (hF.generic.substitute (hA.unpack hF)).convert (hF.subComp hF.weaken (hA.unpack hF))

abbrev fiberBody (Γ A B e b : Expression V) := identity (subTy B (weaken Γ A)) e (subTm b (weaken Γ A))
abbrev fiber (Γ A B e b : Expression V) := Sigma.sigma A (fiberBody Γ A B e b)
abbrev image (Γ A B e b : Expression V) := subTm e
  (pairSub A (weaken Γ (fiber Γ A B e b)) (firstBody Γ A (fiberBody Γ A B e b)))
abbrev homotopyTy (Γ A B e b : Expression V) := identity (subTy B (weaken Γ (fiber Γ A B e b)))
  (image Γ A B e b) (subTm b (weaken Γ (fiber Γ A B e b)))

variable (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hb : Tm (Ω := Ω) Γ B b)
def fiberBodyTyped : Ty (Ω := Ω) (extend Γ A) (fiberBody Γ A B e b) := he.identity (hb.substitute hA.weaken)
def fiberSecondTyped : Tm (Ω := Ω) (extend Γ (fiber Γ A B e b)) (homotopyTy Γ A B e b)
    (secondBody Γ A (fiberBody Γ A B e b)) := by
  have hF := fiberBodyTyped hA he hb
  have hf := firstSubTyped hA hF
  exact (secondBodyTyped hA hF).convert
    ((he.identitySub (hb.substitute hA.weaken) hf).transitive
      (Equal.identity
        ((hB.subComp hA.weaken hf).transitive (Equal.subTy (.reflexive _) (firstBase hA hF)))
        (Equal.subTm (.reflexive _) (firstFactor hA hF).symmetric)
        ((hb.subComp hA.weaken hf).transitive (Equal.subTm (.reflexive _) (firstBase hA hF)))))

private abbrev ctxRule : Rule Contextual.signature where
  parameterCount := 11
  hypotheses := 9
  premise := ![
    Contextual.term (.var 0) (.var 1) (.var 4),
    Contextual.family (.var 0) (.var 2),
    Contextual.family (.var 0) (.var 3),
    Contextual.term (Contextual.extend (.var 0) (.var 1)) (Contextual.subTy (.var 2) (Contextual.weaken (.var 0) (.var 1))) (.var 7),
    Contextual.term (Contextual.extend (.var 0) (.var 2)) (Contextual.subTy (.var 3) (Contextual.weaken (.var 0) (.var 2))) (.var 8),
    Contextual.term (.var 0) (.var 3) (.var 9),
    Contextual.term (Contextual.extend (.var 0) (.var 1))
      (Contextual.FiberSquare.homotopyTy (.var 0) (.var 1) (.var 2) (.var 3) (.var 7) (.var 8) (.var 9)) (.var 10),
    Contextual.term (.var 0) (.var 1) (.var 5),
    Contextual.term (.var 0) (Contextual.identity (.var 1) (.var 4) (.var 5)) (.var 6)]
  conclusion := Contextual.term (.var 0)
    (Contextual.FiberSquare.squareAtTy (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10))
    (Contextual.FiberSquare.squareAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10))
private def ctxProof : Derivation Contextual.theory (List.ofFn ctxRule.premise) ctxRule.conclusion := by
  have hh (i : Fin 9) : Derivation Contextual.theory (List.ofFn ctxRule.premise) (ctxRule.premise i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact Contextual.FiberSquare.squareAtTerm (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5) (hh 6) (hh 7) (hh 8)

abbrev fiberArgs (Γ A B e b u v s : Expression V) : Fin 11 → Expression V :=
  ![Γ,fiber Γ A B e b,A,B,u,v,s,firstBody Γ A (fiberBody Γ A B e b),e,b,secondBody Γ A (fiberBody Γ A B e b)]
abbrev fiberSquareJudgment (Γ A B e b u v s : Expression V) : Judgment V :=
  ((ctxRule.inl Sigma.extraSignature).conclusion).subst (fiberArgs Γ A B e b u v s)

set_option linter.unusedVariables false in
/-- The generic square specialized to the actual first and second projections of the source fiber. -/
def fiberSquare (hu : Tm (Ω := Ω) Γ (fiber Γ A B e b) u)
    (hv : Tm (Ω := Ω) Γ (fiber Γ A B e b) v)
    (hs : Tm (Ω := Ω) Γ (identity (fiber Γ A B e b) u v) s) :
    Derivation Sigma.theory Ω (fiberSquareJudgment Γ A B e b u v s) := by
  have retained : Derivation Sigma.theory (List.ofFn (ctxRule.inl Sigma.extraSignature).premise)
      (ctxRule.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain ctxProof
  apply Derivation.instantiateRule retained (fiberArgs Γ A B e b u v s)
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => nomatch i)))))))))
  · convert hu using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert hA using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert hB using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert firstBodyTyped hA (fiberBodyTyped hA he hb) using 1; (repeat' first | rfl | (change Atom.pred _ _ = Atom.pred _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  · convert he using 1; (repeat' first | rfl | (change Atom.pred _ _ = Atom.pred _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  · convert hb using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert fiberSecondTyped hA hB he hb using 1; (repeat' first | rfl | (change Atom.pred _ _ = Atom.pred _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  · convert hv using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert hs using 1; (repeat' first | rfl | (change Atom.pred _ _ = Atom.pred _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))


def firstBodyAt (hu : Tm (Ω := Ω) Γ (Sigma.sigma A F) u) :
    Equal (Ω := Ω) (ordinaryApply Γ (Sigma.sigma A F) u (firstBody Γ A F)) (sigmaFirst Γ A F u) :=
  (hA.generic.subComp (firstSubTyped hA hF) hu.section).transitive
    (Equal.subTm (.reflexive _) (hF.weaken.assoc (hA.unpack hF) hu.section))
def secondBodyAt (hu : Tm (Ω := Ω) Γ (Sigma.sigma A F) u) :
    Equal (Ω := Ω) (ordinaryApply Γ (Sigma.sigma A F) u (secondBody Γ A F)) (sigmaSecond Γ A F u) :=
  hF.generic.subComp (hA.unpack hF) hu.section

private abbrev ctxBetaRule : Rule Contextual.signature := { ctxRule with
  conclusion := .eq
    (Contextual.FiberSquare.squareAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 4)
      (Contextual.reflexivity (.var 1) (.var 4)) (.var 7) (.var 8) (.var 9) (.var 10))
    (Contextual.FiberSquare.branch (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 7) (.var 8) (.var 9) (.var 10)) }
private def ctxBetaProof : Derivation Contextual.theory (List.ofFn ctxBetaRule.premise) ctxBetaRule.conclusion := by
  have hh (i : Fin 9) : Derivation Contextual.theory (List.ofFn ctxBetaRule.premise) (ctxBetaRule.premise i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact Contextual.FiberSquare.squareAtRefl (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5) (hh 6)
abbrev fiberBetaJudgment (Γ A B e b u v s : Expression V) : Judgment V :=
  ((ctxBetaRule.inl Sigma.extraSignature).conclusion).subst (fiberArgs Γ A B e b u v s)

def fiberSquareBeta (hu : Tm (Ω := Ω) Γ (fiber Γ A B e b) u)
    (hv : Tm (Ω := Ω) Γ (fiber Γ A B e b) v)
    (hs : Tm (Ω := Ω) Γ (identity (fiber Γ A B e b) u v) s) :
    Derivation Sigma.theory Ω (fiberBetaJudgment Γ A B e b u v s) := by
  have retained : Derivation Sigma.theory (List.ofFn (ctxBetaRule.inl Sigma.extraSignature).premise)
      (ctxBetaRule.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain ctxBetaProof
  apply Derivation.instantiateRule retained (fiberArgs Γ A B e b u v s)
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => nomatch i)))))))))
  · convert hu using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert hA using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert hB using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert firstBodyTyped hA (fiberBodyTyped hA he hb) using 1; (repeat' first | rfl | (change Atom.pred _ _ = Atom.pred _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  · convert he using 1; (repeat' first | rfl | (change Atom.pred _ _ = Atom.pred _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  · convert hb using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert fiberSecondTyped hA hB he hb using 1; (repeat' first | rfl | (change Atom.pred _ _ = Atom.pred _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  · convert hv using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl
  · convert hs using 1; (repeat' first | rfl | (change Atom.pred _ _ = Atom.pred _ _; congr 1) | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

abbrev fiberCoherenceType (Γ A B e b u v s : Expression V) :=
  let F := fiber Γ A B e b
  let a := firstBody Γ A (fiberBody Γ A B e b)
  let h := secondBody Γ A (fiberBody Γ A B e b)
  let au := ordinaryApply Γ F u a
  let av := ordinaryApply Γ F v a
  let eu := ordinaryApply Γ A au e
  let ev := ordinaryApply Γ A av e
  identity (identity B eu b)
    (Sigma.concat Γ B eu ev b (ordinaryAp Γ A B au av (ordinaryAp Γ F A u v s a) e)
      (ordinaryApply Γ F v h)) (ordinaryApply Γ F u h)
abbrev fiberCoherenceExpression (Γ A B e b u v s : Expression V) :=
  ((Contextual.FiberSquare.squareAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
    (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)).inl Sigma.extraSignature).subst (fiberArgs Γ A B e b u v s)

def fiberCoherence (hu : Tm (Ω := Ω) Γ (fiber Γ A B e b) u)
    (hv : Tm (Ω := Ω) Γ (fiber Γ A B e b) v)
    (hs : Tm (Ω := Ω) Γ (identity (fiber Γ A B e b) u v) s) :
    Tm (Ω := Ω) Γ (fiberCoherenceType Γ A B e b u v s) (fiberCoherenceExpression Γ A B e b u v s) := by
  have result := fiberSquare hA hB he hb hu hv hs
  convert result using 1
  change Atom.pred _ _ = Atom.pred _ _
  congr 1
  funext j
  fin_cases j
  · rfl
  · repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k)
  · rfl

end SquareKit.Internal.DependentJudgments.Sigma.FiberSquare
