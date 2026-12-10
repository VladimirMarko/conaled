import SquareKit.Internal.DependentJudgments.Sigma.PairPaths
import SquareKit.Internal.DependentJudgments.Proposition.Authoring
import SquareKit.GuardedRuleInterpretation

/-! Exact Pi-encoded proposition witnesses and their Sigma path consumers. -/
namespace SquareKit.Internal.DependentJudgments.Proposition.Syntax
variable {V : Type}
abbrev lam (A B t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inr .lam)))) ![A,B,t]
abbrev unlam (A B t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inr .unlam)))) ![A,B,t]
abbrev identitySub (Γ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .id)))))) ![Γ]
abbrev comp (σ τ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .comp)))))) ![σ,τ]
abbrev pairSub (A σ t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .pair)))))) ![A,σ,t]
abbrev sigma (A B : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inr .sigma))))) ![A,B]
abbrev pack (A B : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inr .pack))))) ![A,B]
abbrev unpack (A B : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inr .unpack))))) ![A,B]
abbrev pairwiseContext (Γ A : Expression V) := Proposition.Syntax.extend (Proposition.Syntax.extend Γ A) (Proposition.Syntax.duplicate Γ A)
abbrev sectionSub (Γ A x : Expression V) := pairSub A (identitySub Γ) x
abbrev sigmaUnpackSub (Γ A B z : Expression V) := comp (unpack A B) (sectionSub Γ (sigma A B) z)
abbrev sigmaFirstSub (Γ A B z : Expression V) := comp (Proposition.Syntax.weaken (Proposition.Syntax.extend Γ A) B) (sigmaUnpackSub Γ A B z)
abbrev sigmaFirst (Γ A B z : Expression V) := Proposition.Syntax.subTm (Proposition.Syntax.generic Γ A) (sigmaFirstSub Γ A B z)


abbrev substitution (Δ Γ σ : Expression V) : Judgment V :=
  .pred (.inl (.inl (.inl (.inl (.inl (.inl .substitution)))))) ![Δ,Γ,σ]
abbrev pairwiseMap (Γ A σ x y : Expression V) :=
  pairSub (Proposition.Syntax.duplicate Γ A) (pairSub A σ x) y
abbrev pairwiseApply (Γ A σ x y d : Expression V) :=
  Proposition.Syntax.subTm d (pairwiseMap Γ A σ x y)

end SquareKit.Internal.DependentJudgments.Proposition.Syntax

noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition.Pairwise
open GuardedTheory Syntax
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
variable {V : Type} {Ω : List (Judgment V)}
abbrev Ty (Γ A : Expression V) := Derivation theory Ω (Proposition.Syntax.family Γ A)
abbrev Tm (Γ A t : Expression V) := Derivation theory Ω (Proposition.Syntax.term Γ A t)
abbrev Equal (a b : Expression V) := Derivation theory Ω (.eq a b)

private def liftPi {W : Type} (e : Pi.Expression W) : Expression W :=
  ((e.inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
private def liftPiJudgment {W : Type} (e : Pi.Judgment W) : Judgment W :=
  ((e.inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
private def liftSigma {W : Type} (e : Sigma.Expression W) : Expression W := liftPi (e.inl Pi.extraSignature)
private def liftSigmaJudgment {W : Type} (e : Sigma.Judgment W) : Judgment W := liftPiJudgment (e.inl Pi.extraSignature)

@[local simp] private theorem liftSigma_family (a0 a1 : Sigma.Expression V) :
    liftSigmaJudgment (Sigma.family a0 a1) = Proposition.Syntax.family (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.family, Proposition.Syntax.family, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_term (a0 a1 a2 : Sigma.Expression V) :
    liftSigmaJudgment (Sigma.term a0 a1 a2) = Proposition.Syntax.term (liftSigma a0) (liftSigma a1) (liftSigma a2) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.term, Proposition.Syntax.term, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_extend (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.extend a0 a1) = Proposition.Syntax.extend (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.extend, Proposition.Syntax.extend, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_subTy (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.subTy a0 a1) = Proposition.Syntax.subTy (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.subTy, Proposition.Syntax.subTy, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_subTm (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.subTm a0 a1) = Proposition.Syntax.subTm (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.subTm, Proposition.Syntax.subTm, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_weaken (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.weaken a0 a1) = Proposition.Syntax.weaken (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.weaken, Proposition.Syntax.weaken, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_generic (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.generic a0 a1) = Proposition.Syntax.generic (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.generic, Proposition.Syntax.generic, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_identity (a0 a1 a2 : Sigma.Expression V) :
    liftSigma (Sigma.identity a0 a1 a2) = Proposition.Syntax.identity (liftSigma a0) (liftSigma a1) (liftSigma a2) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.identity, Proposition.Syntax.identity, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_identitySub (a0 : Sigma.Expression V) :
    liftSigma (Sigma.identitySub a0) = Syntax.identitySub (liftSigma a0) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.identitySub, Syntax.identitySub, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_identitySub {W : Type} (a0 : Expression V) (ρ : V → Expression W) :
    (Syntax.identitySub a0).subst ρ = Syntax.identitySub (a0.subst ρ) := by
  simp only [Syntax.identitySub, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_comp (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.comp a0 a1) = Syntax.comp (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.comp, Syntax.comp, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_comp {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (Syntax.comp a0 a1).subst ρ = Syntax.comp (a0.subst ρ) (a1.subst ρ) := by
  simp only [Syntax.comp, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_pair (a0 a1 a2 : Sigma.Expression V) :
    liftSigma (Sigma.pairSub a0 a1 a2) = Syntax.pairSub (liftSigma a0) (liftSigma a1) (liftSigma a2) := by
  simp only [liftSigmaJudgment, liftSigma, liftPiJudgment, liftPi, Sigma.pair, Syntax.pairSub, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_pair {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (Syntax.pairSub a0 a1 a2).subst ρ = Syntax.pairSub (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [Syntax.pairSub, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_sigma (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.sigma a0 a1) = Syntax.sigma (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigma, liftPi, Sigma.sigma, Syntax.sigma, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_sigma {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (Syntax.sigma a0 a1).subst ρ = Syntax.sigma (a0.subst ρ) (a1.subst ρ) := by
  simp only [Syntax.sigma, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_pack (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.pack a0 a1) = Syntax.pack (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigma, liftPi, Sigma.pack, Syntax.pack, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_pack {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (Syntax.pack a0 a1).subst ρ = Syntax.pack (a0.subst ρ) (a1.subst ρ) := by
  simp only [Syntax.pack, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_unpack (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.unpack a0 a1) = Syntax.unpack (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigma, liftPi, Sigma.unpack, Syntax.unpack, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_unpack {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (Syntax.unpack a0 a1).subst ρ = Syntax.unpack (a0.subst ρ) (a1.subst ρ) := by
  simp only [Syntax.unpack, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftPi_family (a0 a1 : Pi.Expression V) :
    liftPiJudgment (Pi.family a0 a1) = Proposition.Syntax.family (liftPi a0) (liftPi a1) := by
  simp only [liftPiJudgment, liftPi, Pi.family, Proposition.Syntax.family, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftPi_term (a0 a1 a2 : Pi.Expression V) :
    liftPiJudgment (Pi.term a0 a1 a2) = Proposition.Syntax.term (liftPi a0) (liftPi a1) (liftPi a2) := by
  simp only [liftPiJudgment, liftPi, Pi.term, Proposition.Syntax.term, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftPi_extend (a0 a1 : Pi.Expression V) :
    liftPi (Pi.extend a0 a1) = Proposition.Syntax.extend (liftPi a0) (liftPi a1) := by
  simp only [liftPiJudgment, liftPi, Pi.extend, Proposition.Syntax.extend, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftPi_pi (a0 a1 : Pi.Expression V) :
    liftPi (Pi.pi a0 a1) = Proposition.Syntax.pi (liftPi a0) (liftPi a1) := by
  simp only [liftPiJudgment, liftPi, Pi.pi, Proposition.Syntax.pi, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftPi_lam (a0 a1 a2 : Pi.Expression V) :
    liftPi (Pi.lam a0 a1 a2) = Syntax.lam (liftPi a0) (liftPi a1) (liftPi a2) := by
  simp only [liftPiJudgment, liftPi, Pi.lam, Syntax.lam, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_lam {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (Syntax.lam a0 a1 a2).subst ρ = Syntax.lam (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [Syntax.lam, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftPi_unlam (a0 a1 a2 : Pi.Expression V) :
    liftPi (Pi.unlam a0 a1 a2) = Syntax.unlam (liftPi a0) (liftPi a1) (liftPi a2) := by
  simp only [liftPiJudgment, liftPi, Pi.unlam, Syntax.unlam, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_unlam {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (Syntax.unlam a0 a1 a2).subst ρ = Syntax.unlam (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [Syntax.unlam, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem liftSigma_var {W : Type} (v : W) : liftSigma (Term.var v) = Term.var v := rfl
@[local simp] private theorem liftPi_var {W : Type} (v : W) : liftPi (Term.var v) = Term.var v := rfl
@[local simp] private theorem liftPi_eq {W : Type} (a b : Pi.Expression W) :
    liftPiJudgment (.eq a b) = .eq (liftPi a) (liftPi b) := rfl
@[local simp] private theorem liftSigma_eq {W : Type} (a b : Sigma.Expression W) :
    liftSigmaJudgment (.eq a b) = .eq (liftSigma a) (liftSigma b) := rfl
@[local simp] private theorem subst_eq {W : Type} (a b : Expression V) (ρ : V → Expression W) :
    (Atom.eq a b).subst ρ = Atom.eq (a.subst ρ) (b.subst ρ) := rfl

private def fromSigma {n : Nat} {prem : List (Sigma.Judgment (Fin n))} {out : Sigma.Judgment (Fin n)}
    (d : Derivation Sigma.theory prem out) (ρ : Fin n → Expression V)
    (h : ∀ p ∈ prem, Derivation theory Ω ((liftSigmaJudgment p).subst ρ)) :
    Derivation theory Ω ((liftSigmaJudgment out).subst ρ) := by
  have e := (((d.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule
  have e' : Derivation theory (prem.map liftSigmaJudgment) (liftSigmaJudgment out) := by
    convert e using 1
    all_goals try simp only [List.map_map]
    all_goals rfl
  let r : Rule Proposition.signature := {
    parameterCount := n
    hypotheses := prem.length
    premise := fun i => liftSigmaJudgment prem[(i : Nat)]
    conclusion := liftSigmaJudgment out }
  have cert : Derivation theory (List.ofFn r.premise) r.conclusion := by
    simpa only [r, List.ofFn_getElem_eq_map] using e'
  exact Derivation.instantiateRule (r := r) cert ρ (fun i => h _ (List.getElem_mem i.isLt))

private def piExtra (ax : Pi.Axiom) (ρ : Fin (Pi.rule ax).parameterCount → Expression V)
    (h : ∀ i, Derivation theory Ω ((liftPiJudgment ((Pi.rule ax).premise i)).subst ρ)) :
    Derivation theory Ω ((liftPiJudgment (Pi.rule ax).conclusion).subst ρ) :=
  Derivation.rule (T := theory) (.inl (.inl (.inl (.inr ax)))) ρ h

variable {Γ A B t : Expression V}

def Ty.pi (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Proposition.Syntax.extend Γ A) B) : Ty (Ω := Ω) Γ (Proposition.Syntax.pi A B) := by
  have e := piExtra (Ω := Ω) .formation ![Γ,A,B]
    (Fin.cases (by simpa [Pi.rule, Pi.formationRule] using hA)
      (Fin.cases (by simpa [Pi.rule, Pi.formationRule] using hB) (fun i => nomatch i)))
  simpa [Pi.rule, Pi.formationRule] using e

def Tm.lam (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Proposition.Syntax.extend Γ A) B)
    (ht : Tm (Ω := Ω) (Proposition.Syntax.extend Γ A) B t) : Tm (Ω := Ω) Γ (Proposition.Syntax.pi A B) (Proposition.Syntax.lam A B t) := by
  have e := piExtra (Ω := Ω) .lam ![Γ,A,B,t]
    (Fin.cases (by simpa [Pi.rule, Pi.branchSchema] using hA)
      (Fin.cases (by simpa [Pi.rule, Pi.branchSchema] using hB)
        (Fin.cases (by simpa [Pi.rule, Pi.branchSchema] using ht) (fun i => nomatch i))))
  simpa [Pi.rule, Pi.branchSchema] using e

def Tm.unlam (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Proposition.Syntax.extend Γ A) B)
    (ht : Tm (Ω := Ω) Γ (Proposition.Syntax.pi A B) t) : Tm (Ω := Ω) (Proposition.Syntax.extend Γ A) B (Proposition.Syntax.unlam A B t) := by
  have e := piExtra (Ω := Ω) .unlam ![Γ,A,B,t]
    (Fin.cases (by simpa [Pi.rule, Pi.functionSchema] using hA)
      (Fin.cases (by simpa [Pi.rule, Pi.functionSchema] using hB)
        (Fin.cases (by simpa [Pi.rule, Pi.functionSchema] using ht) (fun i => nomatch i))))
  simpa [Pi.rule, Pi.functionSchema] using e

def Ty.duplicate (hA : Ty (Ω := Ω) Γ A) :
    Ty (Ω := Ω) (Proposition.Syntax.extend Γ A) (Proposition.Syntax.duplicate Γ A) := by
  let prem : List (Sigma.Judgment (Fin 2)) := [Sigma.family (.var 0) (.var 1)]
  have h : Sigma.Ty (Ω := prem) (.var 0) (.var 1) := .hypothesis (by simp [prem])
  have dt := Sigma.pairwiseDuplicateDerivation h
  have lifted := fromSigma (Ω := Ω) dt ![Γ,A]
  apply (by simpa [Sigma.pairwiseDuplicate, Proposition.Syntax.duplicate] using lifted)
  intro e he
  have he' : e = Sigma.family (.var 0) (.var 1) := by simpa [prem] using he
  subst e
  simpa using hA

def Ty.pairwiseBody (hA : Ty (Ω := Ω) Γ A) :
    Ty (Ω := Ω) (Syntax.pairwiseContext Γ A) (Proposition.Syntax.body Γ A) := by
  let prem : List (Sigma.Judgment (Fin 2)) := [Sigma.family (.var 0) (.var 1)]
  have h : Sigma.Ty (Ω := prem) (.var 0) (.var 1) := .hypothesis (by simp [prem])
  have hdup := Sigma.pairwiseDuplicateDerivation h
  have dt := (h.generic.substitute hdup.weaken).identity hdup.generic
  have lifted := fromSigma (Ω := Ω) dt ![Γ,A]
  apply (by simpa [Sigma.pairwiseDuplicate, Syntax.pairwiseContext, Proposition.Syntax.body, Proposition.Syntax.duplicate] using lifted)
  intro e he
  have he' : e = Sigma.family (.var 0) (.var 1) := by simpa [prem] using he
  subst e
  simpa using hA

def Ty.propInner (hA : Ty (Ω := Ω) Γ A) : Ty (Ω := Ω) (Proposition.Syntax.extend Γ A)
    (Proposition.Syntax.pi (Proposition.Syntax.duplicate Γ A) (Proposition.Syntax.body Γ A)) :=
  hA.duplicate.pi hA.pairwiseBody

def Ty.isPropType (hA : Ty (Ω := Ω) Γ A) : Ty (Ω := Ω) Γ (Proposition.Syntax.isPropType Γ A) :=
  hA.pi hA.propInner

abbrev abstractPairwise (Γ A d : Expression V) :=
  Syntax.lam A (Proposition.Syntax.pi (Proposition.Syntax.duplicate Γ A) (Proposition.Syntax.body Γ A))
    (Syntax.lam (Proposition.Syntax.duplicate Γ A) (Proposition.Syntax.body Γ A) d)
abbrev openWitness (Γ A f : Expression V) :=
  Syntax.unlam (Proposition.Syntax.duplicate Γ A) (Proposition.Syntax.body Γ A)
    (Syntax.unlam A (Proposition.Syntax.pi (Proposition.Syntax.duplicate Γ A) (Proposition.Syntax.body Γ A)) f)

def Tm.abstractPairwise {d : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hd : Tm (Ω := Ω) (Syntax.pairwiseContext Γ A) (Proposition.Syntax.body Γ A) d) :
    Tm (Ω := Ω) Γ (Proposition.Syntax.isPropType Γ A) (abstractPairwise Γ A d) :=
  Tm.lam hA hA.propInner (Tm.lam hA.duplicate hA.pairwiseBody hd)

def Tm.openWitness {f : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hf : Tm (Ω := Ω) Γ (Proposition.Syntax.isPropType Γ A) f) :
    Tm (Ω := Ω) (Syntax.pairwiseContext Γ A) (Proposition.Syntax.body Γ A) (openWitness Γ A f) :=
  Tm.unlam hA.duplicate hA.pairwiseBody (Tm.unlam hA hA.propInner hf)

def recognizePairwise {d : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hd : Tm (Ω := Ω) (Syntax.pairwiseContext Γ A) (Proposition.Syntax.body Γ A) d) :
    Derivation theory Ω (Proposition.Syntax.proposition Γ A) :=
  Proposition.Authoring.recognize Γ A (abstractPairwise Γ A d) hA (Tm.abstractPairwise hA hd)

def recoverPairwise {d : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hd : Tm (Ω := Ω) (Syntax.pairwiseContext Γ A) (Proposition.Syntax.body Γ A) d) :
    Tm (Ω := Ω) (Proposition.Syntax.extend Γ (Proposition.Syntax.trunc A))
      (Proposition.Syntax.subTy A (Proposition.Syntax.weaken Γ (Proposition.Syntax.trunc A)))
      (Proposition.Syntax.eliminate A A (Proposition.Syntax.generic Γ A)) :=
  Proposition.Authoring.recover Γ A (abstractPairwise Γ A d) hA (Tm.abstractPairwise hA hd)

def Tm.beta (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Proposition.Syntax.extend Γ A) B)
    (ht : Tm (Ω := Ω) (Proposition.Syntax.extend Γ A) B t) :
    Equal (Ω := Ω) (Proposition.Syntax.unlam A B (Proposition.Syntax.lam A B t)) t := by
  have e := piExtra (Ω := Ω) .beta ![Γ,A,B,t]
    (Fin.cases (by simpa [Pi.rule, Pi.branchSchema] using hA)
      (Fin.cases (by simpa [Pi.rule, Pi.branchSchema] using hB)
        (Fin.cases (by simpa [Pi.rule, Pi.branchSchema] using ht) (fun i => nomatch i))))
  simpa [Pi.rule, Pi.branchSchema] using e

def Tm.eta (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Proposition.Syntax.extend Γ A) B)
    (ht : Tm (Ω := Ω) Γ (Proposition.Syntax.pi A B) t) :
    Equal (Ω := Ω) (Proposition.Syntax.lam A B (Proposition.Syntax.unlam A B t)) t := by
  have e := piExtra (Ω := Ω) .eta ![Γ,A,B,t]
    (Fin.cases (by simpa [Pi.rule, Pi.functionSchema] using hA)
      (Fin.cases (by simpa [Pi.rule, Pi.functionSchema] using hB)
        (Fin.cases (by simpa [Pi.rule, Pi.functionSchema] using ht) (fun i => nomatch i))))
  simpa [Pi.rule, Pi.functionSchema] using e

def Equal.lam {u v : Expression V} (he : Equal (Ω := Ω) u v) :
    Equal (Ω := Ω) (Proposition.Syntax.lam A B u) (Proposition.Syntax.lam A B v) :=
  Derivation.congruence (T := theory) (.inl (.inl (.inl (.inr .lam))))
    (Fin.cases (.reflexive A) (Fin.cases (.reflexive B) (Fin.cases he (fun i => nomatch i))))
def Equal.unlam {u v : Expression V} (he : Equal (Ω := Ω) u v) :
    Equal (Ω := Ω) (Proposition.Syntax.unlam A B u) (Proposition.Syntax.unlam A B v) :=
  Derivation.congruence (T := theory) (.inl (.inl (.inl (.inr .unlam))))
    (Fin.cases (.reflexive A) (Fin.cases (.reflexive B) (Fin.cases he (fun i => nomatch i))))

def openAbstract {d : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hd : Tm (Ω := Ω) (Syntax.pairwiseContext Γ A) (Proposition.Syntax.body Γ A) d) :
    Equal (Ω := Ω) (openWitness Γ A (abstractPairwise Γ A d)) d :=
  (Equal.unlam (Tm.beta hA hA.propInner (Tm.lam hA.duplicate hA.pairwiseBody hd))).transitive
    (Tm.beta hA.duplicate hA.pairwiseBody hd)

def abstractOpen {f : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hf : Tm (Ω := Ω) Γ (Proposition.Syntax.isPropType Γ A) f) :
    Equal (Ω := Ω) (abstractPairwise Γ A (openWitness Γ A f)) f :=
  (Equal.lam (Tm.eta hA.duplicate hA.pairwiseBody (Tm.unlam hA hA.propInner hf))).transitive
    (Tm.eta hA hA.propInner hf)


@[local simp] private theorem liftSigma_sigmaFirst (Γ A B z : Sigma.Expression V) :
    liftSigma (Sigma.sigmaFirst Γ A B z) =
      Syntax.sigmaFirst (liftSigma Γ) (liftSigma A) (liftSigma B) (liftSigma z) := by
  simp [Sigma.sigmaFirst, Sigma.sigmaFirstSub, Sigma.sigmaUnpackSub,
    Sigma.sectionSub, Syntax.sigmaFirst, Syntax.sigmaFirstSub, Syntax.sigmaUnpackSub, Syntax.sectionSub]

@[local simp] private theorem subst_sigmaFirst {W : Type} (Γ A B z : Expression V) (ρ : V → Expression W) :
    (Syntax.sigmaFirst Γ A B z).subst ρ = Syntax.sigmaFirst (Γ.subst ρ) (A.subst ρ) (B.subst ρ) (z.subst ρ) := by
  simp [Syntax.sigmaFirst, Syntax.sigmaFirstSub, Syntax.sigmaUnpackSub, Syntax.sectionSub]

abbrev sourcePropFiberPath (Γ A B z w p d : Expression V) : Expression V :=
  (liftSigma (Sigma.propFiberPath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))).subst ![Γ,A,B,z,w,p,d]

private abbrev propFiberPathPremises : List (Sigma.Judgment (Fin 7)) :=
  [Sigma.family (.var 0) (.var 1),
   Sigma.family (Sigma.extend (.var 0) (.var 1)) (.var 2),
   Sigma.term (.var 0) (Sigma.sigma (.var 1) (.var 2)) (.var 3),
   Sigma.term (.var 0) (Sigma.sigma (.var 1) (.var 2)) (.var 4),
   Sigma.term (.var 0)
     (Sigma.identity (.var 1)
       (Sigma.sigmaFirst (.var 0) (.var 1) (.var 2) (.var 3))
       (Sigma.sigmaFirst (.var 0) (.var 1) (.var 2) (.var 4))) (.var 5),
   Sigma.term
     (Sigma.pairwiseContext (Sigma.extend (.var 0) (.var 1)) (.var 2))
     (Sigma.pairwiseBody (Sigma.extend (.var 0) (.var 1)) (.var 2)) (.var 6)]

private def propFiberPathTemplate : Derivation Sigma.theory propFiberPathPremises
    (Sigma.term (.var 0) (Sigma.identity (Sigma.sigma (.var 1) (.var 2)) (.var 3) (.var 4))
      (Sigma.propFiberPath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) :=
  Sigma.Tm.propFiberPath
    (.hypothesis (by simp [propFiberPathPremises]))
    (.hypothesis (by simp [propFiberPathPremises]))
    (.hypothesis (by simp [propFiberPathPremises]))
    (.hypothesis (by simp [propFiberPathPremises]))
    (.hypothesis (by simp [propFiberPathPremises]))
    (.hypothesis (by simp [propFiberPathPremises]))

def Tm.propFiberPathOpen {z w p d : Expression V}
    (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Proposition.Syntax.extend Γ A) B)
    (hz : Tm (Ω := Ω) Γ (Syntax.sigma A B) z) (hw : Tm (Ω := Ω) Γ (Syntax.sigma A B) w)
    (hp : Tm (Ω := Ω) Γ (Proposition.Syntax.identity A (Syntax.sigmaFirst Γ A B z) (Syntax.sigmaFirst Γ A B w)) p)
    (hd : Tm (Ω := Ω) (Syntax.pairwiseContext (Proposition.Syntax.extend Γ A) B)
      (Proposition.Syntax.body (Proposition.Syntax.extend Γ A) B) d) :
    Tm (Ω := Ω) Γ (Proposition.Syntax.identity (Syntax.sigma A B) z w) (sourcePropFiberPath Γ A B z w p d) := by
  have lifted := fromSigma (Ω := Ω) propFiberPathTemplate ![Γ,A,B,z,w,p,d]
  apply (by simpa only [liftSigma_term, liftSigma_identity, liftSigma_sigma, liftSigma_var,
    Proposition.Syntax.subst_term, Proposition.Syntax.subst_identity, subst_sigma,
    Proposition.Syntax.subst_var, Matrix.cons_val_zero, Matrix.cons_val_succ] using lifted)
  intro e he
  classical
  by_cases h0 : e = propFiberPathPremises[0]
  · subst e
    simpa [propFiberPathPremises] using hA
  by_cases h1 : e = propFiberPathPremises[1]
  · subst e
    simpa [propFiberPathPremises] using hB
  by_cases h2 : e = propFiberPathPremises[2]
  · subst e
    simpa [propFiberPathPremises] using hz
  by_cases h3 : e = propFiberPathPremises[3]
  · subst e
    simpa [propFiberPathPremises] using hw
  by_cases h4 : e = propFiberPathPremises[4]
  · subst e
    simpa [propFiberPathPremises] using hp
  by_cases h5 : e = propFiberPathPremises[5]
  · subst e
    simpa [propFiberPathPremises, Sigma.pairwiseContext, Sigma.pairwiseBody,
      Sigma.pairwiseDuplicate, Syntax.pairwiseContext, Proposition.Syntax.body, Proposition.Syntax.duplicate] using hd
  exact False.elim (by simp_all [propFiberPathPremises])

def Tm.propFiberPathWitness {z w p f : Expression V}
    (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Proposition.Syntax.extend Γ A) B)
    (hz : Tm (Ω := Ω) Γ (Syntax.sigma A B) z) (hw : Tm (Ω := Ω) Γ (Syntax.sigma A B) w)
    (hp : Tm (Ω := Ω) Γ (Proposition.Syntax.identity A (Syntax.sigmaFirst Γ A B z) (Syntax.sigmaFirst Γ A B w)) p)
    (hf : Tm (Ω := Ω) (Proposition.Syntax.extend Γ A)
      (Proposition.Syntax.isPropType (Proposition.Syntax.extend Γ A) B) f) :
    Tm (Ω := Ω) Γ (Proposition.Syntax.identity (Syntax.sigma A B) z w)
      (sourcePropFiberPath Γ A B z w p (Proposition.Pairwise.openWitness (Proposition.Syntax.extend Γ A) B f)) :=
  Tm.propFiberPathOpen hA hB hz hw hp (Tm.openWitness hB hf)

def Tm.propFiberPathProposition {z w p : Expression V}
    (hA : Ty (Ω := Ω) Γ A)
    (hz : Tm (Ω := Ω) Γ (Syntax.sigma A B) z) (hw : Tm (Ω := Ω) Γ (Syntax.sigma A B) w)
    (hp : Tm (Ω := Ω) Γ (Proposition.Syntax.identity A (Syntax.sigmaFirst Γ A B z) (Syntax.sigmaFirst Γ A B w)) p)
    (hprop : Derivation theory Ω (Proposition.Syntax.proposition (Proposition.Syntax.extend Γ A) B)) :
    Tm (Ω := Ω) Γ (Proposition.Syntax.identity (Syntax.sigma A B) z w)
      (sourcePropFiberPath Γ A B z w p (Proposition.Pairwise.openWitness (Proposition.Syntax.extend Γ A) B (Proposition.Syntax.witness B))) :=
  Tm.propFiberPathWitness hA
    (Proposition.Authoring.family (Proposition.Syntax.extend Γ A) B hprop) hz hw hp
    (Proposition.Authoring.witness (Proposition.Syntax.extend Γ A) B hprop)


@[local simp] private theorem liftSigma_substitution (a b c : Sigma.Expression V) :
    liftSigmaJudgment (Sigma.substitution a b c) =
      Syntax.substitution (liftSigma a) (liftSigma b) (liftSigma c) := by
  simp only [liftSigmaJudgment, liftPiJudgment, liftSigma, liftPi,
    Sigma.substitution, Syntax.substitution, Atom.inl, Term.inl]
  congr 1
  funext j; fin_cases j <;> rfl

@[local simp] private theorem subst_substitution {W : Type} (a b c : Expression V)
    (ρ : V → Expression W) :
    (Syntax.substitution a b c).subst ρ =
      Syntax.substitution (a.subst ρ) (b.subst ρ) (c.subst ρ) := by
  simp only [Syntax.substitution, Atom.subst]
  congr 1
  funext j; fin_cases j <;> rfl

private abbrev applyPremises : List (Sigma.Judgment (Fin 7)) :=
  [Sigma.family (.var 0) (.var 2),
   Sigma.substitution (.var 1) (.var 0) (.var 3),
   Sigma.term (.var 1) (Sigma.subTy (.var 2) (.var 3)) (.var 4),
   Sigma.term (.var 1) (Sigma.subTy (.var 2) (.var 3)) (.var 5),
   Sigma.term (Sigma.pairwiseContext (.var 0) (.var 2))
     (Sigma.pairwiseBody (.var 0) (.var 2)) (.var 6)]
private def applyTemplate : Derivation Sigma.theory applyPremises
    (Sigma.term (.var 1) (Sigma.identity (Sigma.subTy (.var 2) (.var 3)) (.var 4) (.var 5))
      (Sigma.pairwiseApply (.var 0) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) :=
  Sigma.Tm.pairwiseApply (.hypothesis (by simp [applyPremises]))
    (.hypothesis (by simp [applyPremises])) (.hypothesis (by simp [applyPremises]))
    (.hypothesis (by simp [applyPremises])) (.hypothesis (by simp [applyPremises]))

/-- Apply a pairwise identity derivation after an arbitrary contextual substitution. -/
def Tm.applyOpenWitness {Δ σ x y d : Expression V}
    (hA : Ty (Ω := Ω) Γ A)
    (hs : Derivation theory Ω (Syntax.substitution Δ Γ σ))
    (hx : Tm (Ω := Ω) Δ (Proposition.Syntax.subTy A σ) x)
    (hy : Tm (Ω := Ω) Δ (Proposition.Syntax.subTy A σ) y)
    (hd : Tm (Ω := Ω) (Syntax.pairwiseContext Γ A) (Proposition.Syntax.body Γ A) d) :
    Tm (Ω := Ω) Δ (Proposition.Syntax.identity (Proposition.Syntax.subTy A σ) x y)
      (Syntax.pairwiseApply Γ A σ x y d) := by
  have lifted := fromSigma (Ω := Ω) applyTemplate ![Γ,Δ,A,σ,x,y,d]
  apply (by simpa [Sigma.pairwiseApply, Sigma.pairwiseMap, Sigma.pairwiseDuplicate,
    Syntax.pairwiseApply, Syntax.pairwiseMap, Proposition.Syntax.duplicate] using lifted)
  intro e he
  classical
  by_cases h0 : e = applyPremises[0]
  · subst e; simpa [applyPremises] using hA
  by_cases h1 : e = applyPremises[1]
  · subst e; simpa [applyPremises] using hs
  by_cases h2 : e = applyPremises[2]
  · subst e; simpa [applyPremises] using hx
  by_cases h3 : e = applyPremises[3]
  · subst e; simpa [applyPremises] using hy
  by_cases h4 : e = applyPremises[4]
  · subst e
    simpa [applyPremises, Sigma.pairwiseContext, Sigma.pairwiseBody,
      Sigma.pairwiseDuplicate, Syntax.pairwiseContext, Proposition.Syntax.body,
      Proposition.Syntax.duplicate] using hd
  exact False.elim (by simp_all [applyPremises])

/-- Use the exact two-Pi witness on any two terms in a substituted family. -/
def Tm.applyWitness {Δ σ x y f : Expression V}
    (hA : Ty (Ω := Ω) Γ A)
    (hs : Derivation theory Ω (Syntax.substitution Δ Γ σ))
    (hx : Tm (Ω := Ω) Δ (Proposition.Syntax.subTy A σ) x)
    (hy : Tm (Ω := Ω) Δ (Proposition.Syntax.subTy A σ) y)
    (hf : Tm (Ω := Ω) Γ (Proposition.Syntax.isPropType Γ A) f) :
    Tm (Ω := Ω) Δ (Proposition.Syntax.identity (Proposition.Syntax.subTy A σ) x y)
      (Syntax.pairwiseApply Γ A σ x y (Proposition.Pairwise.openWitness Γ A f)) :=
  Tm.applyOpenWitness hA hs hx hy (Tm.openWitness hA hf)

end SquareKit.Internal.DependentJudgments.Proposition.Pairwise
