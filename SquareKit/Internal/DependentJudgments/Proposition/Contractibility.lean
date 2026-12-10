import SquareKit.Internal.DependentJudgments.Proposition.Pairwise

/-! Contractibility as a center and a dependent function of identities.
The family and projections are derived from the existing Sigma and Pi rules. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition.Contractibility
open GuardedTheory SquareKit.Internal.DependentJudgments.Proposition.Pairwise
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B t : Expression V}

private def sigmaForm (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Syntax.extend Γ A) B) :
    Ty (Ω := Ω) Γ (Syntax.sigma A B) := by
  have h := Derivation.rule (T := theory) (Γ := Ω)
    (.inl (.inl (.inl (.inl (.inr Sigma.Axiom.formation))))) ![Γ,A,B]
    (Fin.cases (by convert hA using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
      (Fin.cases (by convert hB using 1; (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k)))) (fun i => nomatch i)))
  convert h using 1; (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k)))

private abbrev liftRule (r : Rule Sigma.signature) : Rule Proposition.signature :=
  ((((r.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature)

private def fromSigma (r : Rule Sigma.signature)
    (h : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Proposition.Expression V)
    (hp : ∀ i, Derivation theory Ω (((liftRule r).premise i).subst ρ)) :
    Derivation theory Ω ((liftRule r).conclusion.subst ρ) := by
  have lifted := ((((h.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule)
  have cert : Derivation Proposition.theory (List.ofFn (liftRule r).premise) (liftRule r).conclusion := by
    simpa only [liftRule, Rule.inl, List.map_ofFn, Function.comp_def] using lifted
  exact Derivation.instantiateRule cert ρ hp

abbrev first (Γ A B z : Proposition.Expression V) :=
  Syntax.subTm (Syntax.generic Γ A)
    (Syntax.comp (Syntax.weaken (Syntax.extend Γ A) B)
      (Syntax.comp (Syntax.unpack A B) (Syntax.pairSub (Syntax.sigma A B) (Syntax.identitySub Γ) z)))

def sigmaFirst (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Syntax.extend Γ A) B)
    (hz : Tm (Ω := Ω) Γ (Syntax.sigma A B) t) : Tm (Ω := Ω) Γ A (first Γ A B t) := by
  let r : Rule Sigma.signature := {
    parameterCount := 4, hypotheses := 3,
    premise := ![Sigma.family (.var 0) (.var 1), Sigma.family (Sigma.extend (.var 0) (.var 1)) (.var 2),
      Sigma.term (.var 0) (Sigma.sigma (.var 1) (.var 2)) (.var 3)],
    conclusion := Sigma.term (.var 0) (.var 1) (Sigma.sigmaFirst (.var 0) (.var 1) (.var 2) (.var 3)) }
  have h : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    Sigma.Tm.sigmaFirst (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩))
  have out := fromSigma (Ω := Ω) r h ![Γ,A,B,t]
    (Fin.cases (by convert hA using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
      (Fin.cases (by convert hB using 1; (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k))))
        (Fin.cases (by convert hz using 1; (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k)))) (fun i => nomatch i))))
  convert out using 1; (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext k; fin_cases k)))

abbrev contraction (Γ A : Proposition.Expression V) := Syntax.pi (Syntax.duplicate Γ A) (Syntax.body Γ A)
abbrev isContr (Γ A : Proposition.Expression V) := Syntax.sigma A (contraction Γ A)

def contractionType (hA : Ty (Ω := Ω) Γ A) : Ty (Ω := Ω) (Syntax.extend Γ A) (contraction Γ A) :=
  Pairwise.Ty.propInner hA

def isContrType (hA : Ty (Ω := Ω) Γ A) : Ty (Ω := Ω) Γ (isContr Γ A) :=
  sigmaForm hA (contractionType hA)

def center (hA : Ty (Ω := Ω) Γ A) (hc : Tm (Ω := Ω) Γ (isContr Γ A) t) :
    Tm (Ω := Ω) Γ A (first Γ A (contraction Γ A) t) := sigmaFirst hA (contractionType hA) hc


abbrev pairValue (Γ A B x b : Expression V) :=
  Syntax.subTm (Syntax.generic Γ (Syntax.sigma A B))
    (Syntax.comp (Syntax.pack A B) (Syntax.pairSub B (Syntax.sectionSub Γ A x) b))

private def applySection {x b : Expression V} (hx : Tm (Ω := Ω) Γ A x)
    (hb : Tm (Ω := Ω) (Syntax.extend Γ A) B b) :
    Tm (Ω := Ω) Γ (Syntax.subTy B (Syntax.sectionSub Γ A x)) (Syntax.subTm b (Syntax.sectionSub Γ A x)) := by
  let r : Rule Sigma.signature := {
    parameterCount := 5, hypotheses := 2,
    premise := ![Sigma.term (.var 0) (.var 1) (.var 3),
      Sigma.term (Sigma.extend (.var 0) (.var 1)) (.var 2) (.var 4)],
    conclusion := Sigma.term (.var 0) (Sigma.subTy (.var 2) (Sigma.sectionSub (.var 0) (.var 1) (.var 3)))
      (Sigma.subTm (.var 4) (Sigma.sectionSub (.var 0) (.var 1) (.var 3))) }
  have d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    Sigma.Tm.substitute (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
      (Sigma.Tm.section (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)))
  have h := fromSigma (Ω := Ω) r d ![Γ,A,B,x,b]
    (Fin.cases (by convert hx using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
      (Fin.cases (by convert hb using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))) (fun i => nomatch i)))
  convert h using 1
  change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

private def pairValueTyped {x b : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hB : Ty (Ω := Ω) (Syntax.extend Γ A) B) (hx : Tm (Ω := Ω) Γ A x)
    (hb : Tm (Ω := Ω) Γ (Syntax.subTy B (Syntax.sectionSub Γ A x)) b) :
    Tm (Ω := Ω) Γ (Syntax.sigma A B) (pairValue Γ A B x b) := by
  let r := Sigma.pairRule
  have d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    Sigma.Tm.pair (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨3,rfl⟩))
  have h := fromSigma (Ω := Ω) r d ![Γ,A,B,x,b]
    (Fin.cases (by convert hA using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
      (Fin.cases (by convert hB using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)))
        (Fin.cases (by convert hx using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
          (Fin.cases (by convert hb using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))) (fun i => nomatch i)))))
  convert h using 1
  change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

abbrev ofProposition (Γ A x : Expression V) :=
  pairValue Γ A (contraction Γ A) x
    (Syntax.subTm (Syntax.unlam A (contraction Γ A) (Syntax.witness A)) (Syntax.sectionSub Γ A x))

/-- An inhabited proposition has a uniform source contractibility witness. -/
def ofPropositionTyped {x : Expression V}
    (hp : Derivation theory Ω (Syntax.proposition Γ A)) (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) Γ (isContr Γ A) (ofProposition Γ A x) :=
  pairValueTyped (Authoring.family Γ A hp) (contractionType (Authoring.family Γ A hp)) hx
    (applySection hx (Pairwise.Tm.unlam (Authoring.family Γ A hp)
      (contractionType (Authoring.family Γ A hp)) (Authoring.witness Γ A hp)))

private def firstPair {x b : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hB : Ty (Ω := Ω) (Syntax.extend Γ A) B) (hx : Tm (Ω := Ω) Γ A x)
    (hb : Tm (Ω := Ω) Γ (Syntax.subTy B (Syntax.sectionSub Γ A x)) b) :
    Equal (Ω := Ω) (first Γ A B (pairValue Γ A B x b)) x := by
  let r : Rule Sigma.signature := { Sigma.pairRule with
    conclusion := .eq
      (Sigma.sigmaFirst (.var 0) (.var 1) (.var 2)
        (Sigma.pair (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) (.var 3) }
  have d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion :=
    Sigma.sigmaFirstPair (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨3,rfl⟩))
  have h := fromSigma (Ω := Ω) r d ![Γ,A,B,x,b]
    (Fin.cases (by convert hA using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
      (Fin.cases (by convert hB using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)))
        (Fin.cases (by convert hx using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
          (Fin.cases (by convert hb using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))) (fun i => nomatch i)))))
  convert h using 1
  change Atom.eq _ _ = Atom.eq _ _
  congr 1
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

/-- Building contractibility from a proposition preserves the supplied center judgmentally. -/
def ofPropositionCenter {x : Expression V}
    (hp : Derivation theory Ω (Syntax.proposition Γ A)) (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (first Γ A (contraction Γ A) (ofProposition Γ A x)) x :=
  firstPair (Authoring.family Γ A hp) (contractionType (Authoring.family Γ A hp)) hx
    (applySection hx (Pairwise.Tm.unlam (Authoring.family Γ A hp)
      (contractionType (Authoring.family Γ A hp)) (Authoring.witness Γ A hp)))

end SquareKit.Internal.DependentJudgments.Proposition.Contractibility
