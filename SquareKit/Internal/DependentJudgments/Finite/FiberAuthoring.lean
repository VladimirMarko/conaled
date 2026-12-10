import SquareKit.Internal.DependentJudgments.Sigma.InjectiveFiber
import SquareKit.Internal.DependentJudgments.Sigma.ReindexAuthoring
import SquareKit.Internal.DependentJudgments.Proposition.Pairwise
import SquareKit.Internal.DependentJudgments.Finite.Reindexing
import SquareKit.GuardedRuleInterpretation

/-! Finite-theory authoring support for injective fibers. Signature transport is
localized here; clients use typed operations and the shared Sigma path proof. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Fiber.Inclusion
private def liftPi {W : Type} (e : Pi.Expression W) : Proposition.Expression W :=
  ((e.inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
private def liftPiJudgment {W : Type} (e : Pi.Judgment W) : Proposition.Judgment W :=
  ((e.inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
private def liftSigma {W : Type} (e : Sigma.Expression W) : Proposition.Expression W := liftPi (e.inl Pi.extraSignature)
private def liftSigmaJudgment {W : Type} (e : Sigma.Judgment W) : Proposition.Judgment W := liftPiJudgment (e.inl Pi.extraSignature)
end SquareKit.Internal.DependentJudgments.Finite.Fiber.Inclusion

namespace SquareKit.Internal.DependentJudgments.Finite.Fiber
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
abbrev Expression := Finite.Expression
abbrev Judgment := Finite.Judgment
abbrev theory := Finite.Reindexing.theory
variable {V : Type} {Ω : List (Judgment V)}
abbrev context (Γ : Expression V) : Judgment V := Finite.Syntax.context Γ
abbrev family (Γ A : Expression V) : Judgment V := Finite.Syntax.family Γ A
abbrev term (Γ A t : Expression V) : Judgment V := Finite.Syntax.term Γ A t
abbrev substitution (Δ Γ σ : Expression V) : Judgment V := Finite.Reindexing.substitution Δ Γ σ
abbrev extend (Γ A : Expression V) : Expression V := Finite.Syntax.extend Γ A
abbrev identitySub (Γ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .id))))))))) ![Γ]
abbrev comp (σ τ : Expression V) : Expression V := Finite.Reindexing.comp σ τ
abbrev subTy (A σ : Expression V) : Expression V := Finite.Syntax.subTy A σ
abbrev subTm (t σ : Expression V) : Expression V := Finite.Reindexing.subTm t σ
abbrev weaken (Γ A : Expression V) : Expression V := Finite.Syntax.weaken Γ A
abbrev generic (Γ A : Expression V) : Expression V := Finite.Reindexing.generic Γ A
abbrev pair (A σ t : Expression V) : Expression V := Finite.Reindexing.pairSub A σ t
abbrev identity (A x y : Expression V) : Expression V := Finite.Syntax.identity A x y
abbrev sigma (A B : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr .sigma)))))))) ![A,B]
abbrev pack (A B : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr .pack)))))))) ![A,B]
abbrev unpack (A B : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr .unpack)))))))) ![A,B]
abbrev Ty (Γ A : Expression V) := Derivation theory Ω (family Γ A)
abbrev Tm (Γ A t : Expression V) := Derivation theory Ω (term Γ A t)
abbrev Sub (Δ Γ σ : Expression V) := Derivation theory Ω (substitution Δ Γ σ)
abbrev Equal (a b : Expression V) := Derivation theory Ω (.eq a b)
abbrev PropTy (Γ A : Expression V) := Derivation theory Ω (Finite.Syntax.proposition Γ A)
abbrev duplicate (Γ A : Expression V) := subTy A (weaken Γ A)
abbrev pairwiseContext (Γ A : Expression V) := extend (extend Γ A) (duplicate Γ A)
abbrev pairwiseBody (Γ A : Expression V) :=
  identity (subTy (duplicate Γ A) (weaken (extend Γ A) (duplicate Γ A)))
    (subTm (generic Γ A) (weaken (extend Γ A) (duplicate Γ A))) (generic (extend Γ A) (duplicate Γ A))
abbrev lift (Δ A σ : Expression V) := pair A (comp σ (weaken Δ (subTy A σ))) (generic Δ (subTy A σ))
abbrev genericBase (Γ A : Expression V) := comp (weaken Γ A) (weaken (extend Γ A) (duplicate Γ A))
abbrev genericFirst (Γ A : Expression V) := subTm (generic Γ A) (weaken (extend Γ A) (duplicate Γ A))
abbrev genericSecond (Γ A : Expression V) := generic (extend Γ A) (duplicate Γ A)
abbrev applyAt (A e σ x : Expression V) := subTm e (pair A σ x)
abbrev imageRelation (Γ A C e : Expression V) :=
  identity (subTy C (genericBase Γ A)) (applyAt A e (genericBase Γ A) (genericFirst Γ A))
    (applyAt A e (genericBase Γ A) (genericSecond Γ A))
abbrev injectivityContext (Γ A C e : Expression V) := extend (pairwiseContext Γ A) (imageRelation Γ A C e)
abbrev injectivityBody (Γ A C e : Expression V) := subTy (pairwiseBody Γ A) (weaken (pairwiseContext Γ A) (imageRelation Γ A C e))
abbrev fiberBody (Γ A C e i : Expression V) := identity (subTy C (weaken Γ A)) e (subTm i (weaken Γ A))
abbrev fiber (Γ A C e i : Expression V) := sigma A (fiberBody Γ A C e i)
abbrev fiberPairContext (Γ A C e i : Expression V) := pairwiseContext Γ (fiber Γ A C e i)
abbrev fiberPairBase (Γ A C e i : Expression V) := genericBase Γ (fiber Γ A C e i)
abbrev pulledFiberBody (Γ A C e i : Expression V) := subTy (fiberBody Γ A C e i) (lift (fiberPairContext Γ A C e i) A (fiberPairBase Γ A C e i))
abbrev pulledFiberFirst (Γ A C e i : Expression V) := subTy A (fiberPairBase Γ A C e i)

private def liftProposition {W : Type} (e : Proposition.Expression W) : Expression W :=
  ((e.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private def liftPropositionJudgment {W : Type} (e : Proposition.Judgment W) : Judgment W :=
  ((e.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private def liftSigma {W : Type} (e : Sigma.Expression W) : Expression W := liftProposition (Inclusion.liftSigma e)
private def liftSigmaJudgment {W : Type} (e : Sigma.Judgment W) : Judgment W := liftPropositionJudgment (Inclusion.liftSigmaJudgment e)
@[local simp] private theorem liftSigma_context (a0 : Sigma.Expression V) :
    liftSigmaJudgment (Sigma.context a0) = context (liftSigma a0) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.context, context, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_context {W : Type} (a0 : Expression V) (ρ : V → Expression W) :
    (context a0).subst ρ = context (a0.subst ρ) := by
  simp only [context, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_family (a0 a1 : Sigma.Expression V) :
    liftSigmaJudgment (Sigma.family a0 a1) = family (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.family, family, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_family {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (family a0 a1).subst ρ = family (a0.subst ρ) (a1.subst ρ) := by
  simp only [family, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_term (a0 a1 a2 : Sigma.Expression V) :
    liftSigmaJudgment (Sigma.term a0 a1 a2) = term (liftSigma a0) (liftSigma a1) (liftSigma a2) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.term, term, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_term {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (term a0 a1 a2).subst ρ = term (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [term, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_substitution (a0 a1 a2 : Sigma.Expression V) :
    liftSigmaJudgment (Sigma.substitution a0 a1 a2) = substitution (liftSigma a0) (liftSigma a1) (liftSigma a2) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.substitution, substitution, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_substitution {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (substitution a0 a1 a2).subst ρ = substitution (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [substitution, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_extend (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.extend a0 a1) = extend (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.extend, extend, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_extend {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (extend a0 a1).subst ρ = extend (a0.subst ρ) (a1.subst ρ) := by
  simp only [extend, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_identitySub (a0 : Sigma.Expression V) :
    liftSigma (Sigma.identitySub a0) = identitySub (liftSigma a0) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.identitySub, identitySub, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_identitySub {W : Type} (a0 : Expression V) (ρ : V → Expression W) :
    (identitySub a0).subst ρ = identitySub (a0.subst ρ) := by
  simp only [identitySub, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_comp (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.comp a0 a1) = comp (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.comp, comp, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_comp {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (comp a0 a1).subst ρ = comp (a0.subst ρ) (a1.subst ρ) := by
  simp only [comp, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_subTy (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.subTy a0 a1) = subTy (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.subTy, subTy, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_subTy {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (subTy a0 a1).subst ρ = subTy (a0.subst ρ) (a1.subst ρ) := by
  simp only [subTy, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_subTm (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.subTm a0 a1) = subTm (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.subTm, subTm, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_subTm {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (subTm a0 a1).subst ρ = subTm (a0.subst ρ) (a1.subst ρ) := by
  simp only [subTm, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_weaken (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.weaken a0 a1) = weaken (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.weaken, weaken, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_weaken {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (weaken a0 a1).subst ρ = weaken (a0.subst ρ) (a1.subst ρ) := by
  simp only [weaken, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_generic (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.generic a0 a1) = generic (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.generic, generic, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_generic {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (generic a0 a1).subst ρ = generic (a0.subst ρ) (a1.subst ρ) := by
  simp only [generic, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_pair (a0 a1 a2 : Sigma.Expression V) :
    liftSigma (Sigma.pairSub a0 a1 a2) = pair (liftSigma a0) (liftSigma a1) (liftSigma a2) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.pairSub, pair, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_pair {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (pair a0 a1 a2).subst ρ = pair (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [pair, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_identity (a0 a1 a2 : Sigma.Expression V) :
    liftSigma (Sigma.identity a0 a1 a2) = identity (liftSigma a0) (liftSigma a1) (liftSigma a2) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.identity, identity, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_identity {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (identity a0 a1 a2).subst ρ = identity (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [identity, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_sigma (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.sigma a0 a1) = sigma (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.sigma, sigma, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_sigma {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (sigma a0 a1).subst ρ = sigma (a0.subst ρ) (a1.subst ρ) := by
  simp only [sigma, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_pack (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.pack a0 a1) = pack (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.pack, pack, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_pack {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (pack a0 a1).subst ρ = pack (a0.subst ρ) (a1.subst ρ) := by
  simp only [pack, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_unpack (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.unpack a0 a1) = unpack (liftSigma a0) (liftSigma a1) := by
  simp only [liftSigmaJudgment, liftSigma, liftPropositionJudgment, liftProposition,
    Inclusion.liftSigmaJudgment, Inclusion.liftSigma,
    Inclusion.liftPiJudgment, Inclusion.liftPi, Sigma.unpack, unpack, Atom.inl, Term.inl]
  congr 1
  funext i
  fin_cases i <;> rfl
@[local simp] private theorem subst_unpack {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (unpack a0 a1).subst ρ = unpack (a0.subst ρ) (a1.subst ρ) := by
  simp only [unpack, Atom.subst, Term.subst, Term.app, FinitaryTerm.bind]
  first | rfl | (congr 1; funext i; fin_cases i <;> rfl)
@[local simp] private theorem liftSigma_var {W : Type} (v : W) : liftSigma (Term.var v) = Term.var v := rfl
@[local simp] private theorem subst_var {W : Type} (v : V) (ρ : V → Expression W) : (Term.var v : Expression V).subst ρ = ρ v := rfl
@[local simp] private theorem liftSigma_eq {W : Type} (a b : Sigma.Expression W) :
    liftSigmaJudgment (.eq a b) = .eq (liftSigma a) (liftSigma b) := rfl
@[local simp] private theorem subst_eq {W : Type} (a b : Expression V) (ρ : V → Expression W) :
    (Atom.eq a b).subst ρ = Atom.eq (a.subst ρ) (b.subst ρ) := rfl

private def fromSigma {n : Nat} {prem : List (Sigma.Judgment (Fin n))} {out : Sigma.Judgment (Fin n)}
    (d : Derivation Sigma.theory prem out) (ρ : Fin n → Expression V)
    (h : ∀ p ∈ prem, Derivation theory Ω ((liftSigmaJudgment p).subst ρ)) :
    Derivation theory Ω ((liftSigmaJudgment out).subst ρ) := by
  have e := ((((((d.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule).inl IndexedBase.rule).inl LocalLogic.rule).inl Finite.rule
  have e' : Derivation Finite.theory (prem.map liftSigmaJudgment) (liftSigmaJudgment out) := by
    convert e using 1
    all_goals try simp only [List.map_map]
    all_goals rfl
  have retained := Finite.Reindexing.retain.transport e'
  let r : Rule Finite.signature := {
    parameterCount := n, hypotheses := prem.length,
    premise := fun i => liftSigmaJudgment prem[(i : Nat)], conclusion := liftSigmaJudgment out }
  have cert : Derivation theory (List.ofFn r.premise) r.conclusion := by
    simpa only [r, List.ofFn_getElem_eq_map] using retained
  exact Derivation.instantiateRule (r := r) cert ρ (fun i => h _ (List.getElem_mem i.isLt))
@[local simp] private theorem liftSigma_duplicate (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.pairwiseDuplicate a0 a1) = duplicate (liftSigma a0) (liftSigma a1) := by
  simp [Sigma.pairwiseDuplicate, duplicate]
@[local simp] private theorem subst_duplicate {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (duplicate a0 a1).subst ρ = duplicate (a0.subst ρ) (a1.subst ρ) := by
  simp [duplicate]
@[local simp] private theorem liftSigma_pairwiseContext (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.pairwiseContext a0 a1) = pairwiseContext (liftSigma a0) (liftSigma a1) := by
  simp [Sigma.pairwiseContext, pairwiseContext]
@[local simp] private theorem subst_pairwiseContext {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (pairwiseContext a0 a1).subst ρ = pairwiseContext (a0.subst ρ) (a1.subst ρ) := by
  simp [pairwiseContext]
@[local simp] private theorem liftSigma_pairwiseBody (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.pairwiseBody a0 a1) = pairwiseBody (liftSigma a0) (liftSigma a1) := by
  simp [Sigma.pairwiseBody, pairwiseBody]
@[local simp] private theorem subst_pairwiseBody {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (pairwiseBody a0 a1).subst ρ = pairwiseBody (a0.subst ρ) (a1.subst ρ) := by
  simp [pairwiseBody]
@[local simp] private theorem liftSigma_lift (a0 a1 a2 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.lift a0 a1 a2) = lift (liftSigma a0) (liftSigma a1) (liftSigma a2) := by
  simp [Sigma.InjectiveFiber.lift, lift, Sigma.lift]
@[local simp] private theorem subst_lift {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (lift a0 a1 a2).subst ρ = lift (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp [lift]
@[local simp] private theorem liftSigma_genericBase (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.genericBase a0 a1) = genericBase (liftSigma a0) (liftSigma a1) := by
  simp [Sigma.InjectiveFiber.genericBase, genericBase]
@[local simp] private theorem subst_genericBase {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (genericBase a0 a1).subst ρ = genericBase (a0.subst ρ) (a1.subst ρ) := by
  simp [genericBase]
@[local simp] private theorem liftSigma_genericFirst (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.genericFirst a0 a1) = genericFirst (liftSigma a0) (liftSigma a1) := by
  simp [Sigma.InjectiveFiber.genericFirst, genericFirst]
@[local simp] private theorem subst_genericFirst {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (genericFirst a0 a1).subst ρ = genericFirst (a0.subst ρ) (a1.subst ρ) := by
  simp [genericFirst]
@[local simp] private theorem liftSigma_genericSecond (a0 a1 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.genericSecond a0 a1) = genericSecond (liftSigma a0) (liftSigma a1) := by
  simp [Sigma.InjectiveFiber.genericSecond, genericSecond]
@[local simp] private theorem subst_genericSecond {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (genericSecond a0 a1).subst ρ = genericSecond (a0.subst ρ) (a1.subst ρ) := by
  simp [genericSecond]
@[local simp] private theorem liftSigma_applyAt (a0 a1 a2 a3 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.applyAt a0 a1 a2 a3) = applyAt (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) := by
  simp [Sigma.InjectiveFiber.applyAt, applyAt]
@[local simp] private theorem subst_applyAt {W : Type} (a0 a1 a2 a3 : Expression V) (ρ : V → Expression W) :
    (applyAt a0 a1 a2 a3).subst ρ = applyAt (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) := by
  simp [applyAt]
@[local simp] private theorem liftSigma_imageRelation (a0 a1 a2 a3 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.imageRelation a0 a1 a2 a3) = imageRelation (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) := by
  simp [Sigma.InjectiveFiber.imageRelation, imageRelation]
@[local simp] private theorem subst_imageRelation {W : Type} (a0 a1 a2 a3 : Expression V) (ρ : V → Expression W) :
    (imageRelation a0 a1 a2 a3).subst ρ = imageRelation (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) := by
  simp [imageRelation]
@[local simp] private theorem liftSigma_injectivityContext (a0 a1 a2 a3 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.injectivityContext a0 a1 a2 a3) = injectivityContext (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) := by
  simp [Sigma.InjectiveFiber.injectivityContext, injectivityContext]
@[local simp] private theorem subst_injectivityContext {W : Type} (a0 a1 a2 a3 : Expression V) (ρ : V → Expression W) :
    (injectivityContext a0 a1 a2 a3).subst ρ = injectivityContext (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) := by
  simp [injectivityContext]
@[local simp] private theorem liftSigma_injectivityBody (a0 a1 a2 a3 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.injectivityBody a0 a1 a2 a3) = injectivityBody (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) := by
  simp [Sigma.InjectiveFiber.injectivityBody, injectivityBody]
@[local simp] private theorem subst_injectivityBody {W : Type} (a0 a1 a2 a3 : Expression V) (ρ : V → Expression W) :
    (injectivityBody a0 a1 a2 a3).subst ρ = injectivityBody (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) := by
  simp [injectivityBody]
@[local simp] private theorem liftSigma_fiberBody (a0 a1 a2 a3 a4 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.fiberBody a0 a1 a2 a3 a4) = fiberBody (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) (liftSigma a4) := by
  simp [Sigma.InjectiveFiber.fiberBody, fiberBody]
@[local simp] private theorem subst_fiberBody {W : Type} (a0 a1 a2 a3 a4 : Expression V) (ρ : V → Expression W) :
    (fiberBody a0 a1 a2 a3 a4).subst ρ = fiberBody (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) (a4.subst ρ) := by
  simp [fiberBody]
@[local simp] private theorem liftSigma_fiber (a0 a1 a2 a3 a4 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.fiber a0 a1 a2 a3 a4) = fiber (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) (liftSigma a4) := by
  simp [Sigma.InjectiveFiber.fiber, fiber]
@[local simp] private theorem subst_fiber {W : Type} (a0 a1 a2 a3 a4 : Expression V) (ρ : V → Expression W) :
    (fiber a0 a1 a2 a3 a4).subst ρ = fiber (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) (a4.subst ρ) := by
  simp [fiber]
@[local simp] private theorem liftSigma_fiberPairContext (a0 a1 a2 a3 a4 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.fiberPairContext a0 a1 a2 a3 a4) = fiberPairContext (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) (liftSigma a4) := by
  simp [Sigma.InjectiveFiber.fiberPairContext, fiberPairContext]
@[local simp] private theorem subst_fiberPairContext {W : Type} (a0 a1 a2 a3 a4 : Expression V) (ρ : V → Expression W) :
    (fiberPairContext a0 a1 a2 a3 a4).subst ρ = fiberPairContext (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) (a4.subst ρ) := by
  simp [fiberPairContext]
@[local simp] private theorem liftSigma_fiberPairBase (a0 a1 a2 a3 a4 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.fiberPairBase a0 a1 a2 a3 a4) = fiberPairBase (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) (liftSigma a4) := by
  simp [Sigma.InjectiveFiber.fiberPairBase, fiberPairBase]
@[local simp] private theorem subst_fiberPairBase {W : Type} (a0 a1 a2 a3 a4 : Expression V) (ρ : V → Expression W) :
    (fiberPairBase a0 a1 a2 a3 a4).subst ρ = fiberPairBase (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) (a4.subst ρ) := by
  simp [fiberPairBase]
@[local simp] private theorem liftSigma_pulledFiberBody (a0 a1 a2 a3 a4 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.pulledFiberBody a0 a1 a2 a3 a4) = pulledFiberBody (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) (liftSigma a4) := by
  simp [Sigma.InjectiveFiber.pulledFiberBody, pulledFiberBody]
@[local simp] private theorem subst_pulledFiberBody {W : Type} (a0 a1 a2 a3 a4 : Expression V) (ρ : V → Expression W) :
    (pulledFiberBody a0 a1 a2 a3 a4).subst ρ = pulledFiberBody (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) (a4.subst ρ) := by
  simp [pulledFiberBody]
@[local simp] private theorem liftSigma_pulledFiberFirst (a0 a1 a2 a3 a4 : Sigma.Expression V) :
    liftSigma (Sigma.InjectiveFiber.pulledFiberFirst a0 a1 a2 a3 a4) = pulledFiberFirst (liftSigma a0) (liftSigma a1) (liftSigma a2) (liftSigma a3) (liftSigma a4) := by
  simp [Sigma.InjectiveFiber.pulledFiberFirst, pulledFiberFirst]
@[local simp] private theorem subst_pulledFiberFirst {W : Type} (a0 a1 a2 a3 a4 : Expression V) (ρ : V → Expression W) :
    (pulledFiberFirst a0 a1 a2 a3 a4).subst ρ = pulledFiberFirst (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) (a3.subst ρ) (a4.subst ρ) := by
  simp [pulledFiberFirst]

variable {Γ Δ A B C t e i n x y σ d : Expression V}

def Tm.convert (ht : Tm (Ω := Ω) Γ A t) (eqn : Equal (Ω := Ω) A B) : Tm (Ω := Ω) Γ B t :=
  Derivation.conversion (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .term)))))))))
    (Fin.cases (.reflexive Γ) (Fin.cases eqn (Fin.cases (.reflexive t) (fun j => nomatch j)))) ht

def PropTy.convert (h : PropTy (Ω := Ω) Γ A) (eqn : Equal (Ω := Ω) A B) : PropTy (Ω := Ω) Γ B :=
  Derivation.conversion (T := theory) (.inl (.inl (.inl (.inl (.inl (.inr .proposition))))))
    (Fin.cases (.reflexive Γ) (Fin.cases eqn (fun j => nomatch j))) h

def Equal.identity {a a' u u' v v' : Expression V}
    (ha : Equal (Ω := Ω) a a') (hu : Equal (Ω := Ω) u u') (hv : Equal (Ω := Ω) v v') :
    Equal (Ω := Ω) (identity a u v) (identity a' u' v') :=
  Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr .identity)))))))))
    (Fin.cases ha (Fin.cases hu (Fin.cases hv (fun j => nomatch j))))

def Ty.weaken (hA : Ty (Ω := Ω) Γ A) : Sub (Ω := Ω) (extend Γ A) Γ (Fiber.weaken Γ A) := by
  let prem : List (Sigma.Judgment (Fin 2)) := [Sigma.family (.var 0) (.var 1)]
  have h : Sigma.Ty (Ω := prem) (.var 0) (.var 1) := .hypothesis (by simp [prem])
  have lifted := fromSigma (Ω := Ω) h.weaken ![Γ,A]
  apply (by simpa using lifted)
  intro q hq
  have eqn : q = Sigma.family (.var 0) (.var 1) := by simpa [prem] using hq
  subst q
  simpa using hA

def Tm.substitute (ht : Tm (Ω := Ω) Γ A t) (hs : Sub (Ω := Ω) Δ Γ σ) :
    Tm (Ω := Ω) Δ (subTy A σ) (subTm t σ) := by
  let prem : List (Sigma.Judgment (Fin 5)) :=
    [Sigma.term (.var 0) (.var 2) (.var 3), Sigma.substitution (.var 1) (.var 0) (.var 4)]
  have h : Sigma.Tm (Ω := prem) (.var 0) (.var 2) (.var 3) := .hypothesis (by simp [prem])
  have hσ : Sigma.Sub (Ω := prem) (.var 1) (.var 0) (.var 4) := .hypothesis (by simp [prem])
  have lifted := fromSigma (Ω := Ω) (h.substitute hσ) ![Γ,Δ,A,t,σ]
  apply (by simpa using lifted)
  intro q hq
  classical
  by_cases eqn : q = prem[0]
  · subst q
    simpa [prem] using ht
  by_cases eqn : q = prem[1]
  · subst q
    simpa [prem] using hs
  exact False.elim (by simp_all [prem])

private def liftIndexed {W : Type} (e : IndexedBase.Expression W) : Expression W :=
  (e.inl LocalLogic.extraSignature).inl Finite.extraSignature
private def liftIndexedJudgment {W : Type} (e : IndexedBase.Judgment W) : Judgment W :=
  (e.inl LocalLogic.extraSignature).inl Finite.extraSignature
@[local simp] private theorem liftIndexed_family (a0 a1 : IndexedBase.Expression V) :
    liftIndexedJudgment (IndexedBase.Syntax.family a0 a1) = family (liftIndexed a0) (liftIndexed a1) := by
  simp only [liftIndexedJudgment, liftIndexed, IndexedBase.Syntax.family, family, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftIndexed_term (a0 a1 a2 : IndexedBase.Expression V) :
    liftIndexedJudgment (IndexedBase.Syntax.term a0 a1 a2) = term (liftIndexed a0) (liftIndexed a1) (liftIndexed a2) := by
  simp only [liftIndexedJudgment, liftIndexed, IndexedBase.Syntax.term, term, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftIndexed_substitution (a0 a1 a2 : IndexedBase.Expression V) :
    liftIndexedJudgment (IndexedBase.Syntax.substitution a0 a1 a2) = substitution (liftIndexed a0) (liftIndexed a1) (liftIndexed a2) := by
  simp only [liftIndexedJudgment, liftIndexed, IndexedBase.Syntax.substitution, substitution, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftIndexed_subTy (a0 a1 : IndexedBase.Expression V) :
    liftIndexed (IndexedBase.Syntax.subTy a0 a1) = subTy (liftIndexed a0) (liftIndexed a1) := by
  simp only [liftIndexedJudgment, liftIndexed, IndexedBase.Syntax.subTy, subTy, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftIndexed_subTm (a0 a1 : IndexedBase.Expression V) :
    liftIndexed (IndexedBase.Syntax.subTm a0 a1) = subTm (liftIndexed a0) (liftIndexed a1) := by
  simp only [liftIndexedJudgment, liftIndexed, IndexedBase.Syntax.subTm, subTm, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftIndexed_base (a0 : IndexedBase.Expression V) :
    liftIndexed (IndexedBase.Syntax.base a0) = Finite.Syntax.base (liftIndexed a0) := by
  simp only [liftIndexedJudgment, liftIndexed, IndexedBase.Syntax.base, Finite.Syntax.base, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftIndexed_fiber (a0 : IndexedBase.Expression V) :
    liftIndexed (IndexedBase.Syntax.fiber a0) = Finite.Syntax.fiber (liftIndexed a0) := by
  simp only [liftIndexedJudgment, liftIndexed, IndexedBase.Syntax.fiber, Finite.Syntax.fiber, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_finite_base {W : Type} (a : Expression V) (ρ : V → Expression W) :
    (Finite.Syntax.base a).subst ρ = Finite.Syntax.base (a.subst ρ) := by
  simp only [Finite.Syntax.base, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_finite_fiber {W : Type} (a : Expression V) (ρ : V → Expression W) :
    (Finite.Syntax.fiber a).subst ρ = Finite.Syntax.fiber (a.subst ρ) := by
  simp only [Finite.Syntax.fiber, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftIndexed_var {W : Type} (v : W) : liftIndexed (Term.var v) = Term.var v := rfl
@[local simp] private theorem liftIndexed_eq {W : Type} (a b : IndexedBase.Expression W) :
    liftIndexedJudgment (.eq a b) = .eq (liftIndexed a) (liftIndexed b) := rfl

private def indexed (ax : IndexedBase.Axiom) (ρ : Fin (IndexedBase.rule ax).parameterCount → Expression V)
    (h : ∀ j, Derivation theory Ω ((liftIndexedJudgment ((IndexedBase.rule ax).premise j)).subst ρ)) :
    Derivation theory Ω ((liftIndexedJudgment (IndexedBase.rule ax).conclusion).subst ρ) :=
  Derivation.rule (T := theory) (.inl (.inl (.inl (.inr ax)))) ρ h

def finiteType (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) : Ty (Ω := Ω) Γ (Finite.Syntax.fiber n) := by
  have out := indexed (Ω := Ω) .fiber ![Γ,n]
    (Fin.cases (by simpa [IndexedBase.rule, IndexedBase.fiberRule] using hn) (fun j => nomatch j))
  simpa [IndexedBase.rule, IndexedBase.fiberRule] using out

def baseSub (hs : Sub (Ω := Ω) Δ Γ σ) : Equal (Ω := Ω) (subTy (Finite.Syntax.base Γ) σ) (Finite.Syntax.base Δ) := by
  have out := indexed (Ω := Ω) .baseSub ![Γ,Δ,σ]
    (Fin.cases (by simpa [IndexedBase.rule, IndexedBase.baseSubRule] using hs) (fun j => nomatch j))
  simpa [IndexedBase.rule, IndexedBase.baseSubRule] using out

def finiteSub (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) (hs : Sub (Ω := Ω) Δ Γ σ) :
    Equal (Ω := Ω) (subTy (Finite.Syntax.fiber n) σ) (Finite.Syntax.fiber (subTm n σ)) := by
  have out := indexed (Ω := Ω) .fiberSub ![Γ,n,Δ,σ]
    (Fin.cases (by simpa [IndexedBase.rule, IndexedBase.fiberSubRule] using hn)
      (Fin.cases (by simpa [IndexedBase.rule, IndexedBase.fiberSubRule] using hs) (fun j => nomatch j)))
  simpa [IndexedBase.rule, IndexedBase.fiberSubRule] using out

private def finiteExtra (ax : Finite.Axiom) (ρ : Fin (Finite.rule ax).parameterCount → Expression V)
    (h : ∀ j, Derivation theory Ω (((Finite.rule ax).premise j).subst ρ)) :
    Derivation theory Ω ((Finite.rule ax).conclusion.subst ρ) :=
  Derivation.rule (T := theory) (.inl (.inr ax)) ρ h

@[local simp] private theorem subst_proposition {W : Type} (a b : Expression V) (ρ : V → Expression W) :
    (Finite.Syntax.proposition a b).subst ρ = Finite.Syntax.proposition (a.subst ρ) (b.subst ρ) := by
  simp only [Finite.Syntax.proposition, Atom.subst]
  congr 1
  funext j
  fin_cases j <;> rfl

def finiteIdentityProposition (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (hx : Tm (Ω := Ω) Γ (Finite.Syntax.fiber n) x) (hy : Tm (Ω := Ω) Γ (Finite.Syntax.fiber n) y) :
    PropTy (Ω := Ω) Γ (identity (Finite.Syntax.fiber n) x y) := by
  have out := finiteExtra (Ω := Ω) .identityProposition ![Γ,n,x,y]
    (Fin.cases (by simpa [Finite.rule, Finite.decisionSchema] using hn)
      (Fin.cases (by simpa [Finite.rule, Finite.decisionSchema] using hx)
        (Fin.cases (by simpa [Finite.rule, Finite.decisionSchema] using hy) (fun j => nomatch j))))
  simpa [Finite.rule, Finite.decisionSchema] using out

def finiteIdentityPropositionUnder (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (hs : Sub (Ω := Ω) Δ Γ σ)
    (hx : Tm (Ω := Ω) Δ (subTy (Finite.Syntax.fiber n) σ) x)
    (hy : Tm (Ω := Ω) Δ (subTy (Finite.Syntax.fiber n) σ) y) :
    PropTy (Ω := Ω) Δ (identity (subTy (Finite.Syntax.fiber n) σ) x y) :=
  (finiteIdentityProposition ((hn.substitute hs).convert (baseSub hs))
    (hx.convert (finiteSub hn hs)) (hy.convert (finiteSub hn hs))).convert
    (Equal.identity (finiteSub hn hs).symmetric (.reflexive _) (.reflexive _))

def finiteFiberBodyProposition (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e)
    (hi : Tm (Ω := Ω) Γ (Finite.Syntax.fiber n) i) :
    PropTy (Ω := Ω) (extend Γ A) (fiberBody Γ A (Finite.Syntax.fiber n) e i) :=
  finiteIdentityPropositionUnder hn hA.weaken he (hi.substitute hA.weaken)

private def sigmaStable (ax : Sigma.Reindexing.Axiom) (ρ : Fin (Sigma.Reindexing.rule ax).parameterCount → Expression V)
    (h : ∀ j, Derivation theory Ω ((liftSigmaJudgment ((Sigma.Reindexing.rule ax).premise j)).subst ρ)) :
    Derivation theory Ω ((liftSigmaJudgment (Sigma.Reindexing.rule ax).conclusion).subst ρ) :=
  Derivation.rule (T := theory) (.inr (.localLogic (.proposition (.predicateCode (.truncation (.pi (.sigma ax))))))) ρ h

def sigmaSub (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (extend Γ A) B) (hs : Sub (Ω := Ω) Δ Γ σ) :
    Equal (Ω := Ω) (subTy (sigma A B) σ) (sigma (subTy A σ) (subTy B (lift Δ A σ))) := by
  have out := sigmaStable (Ω := Ω) .sigmaSub ![Γ,A,B,Δ,σ]
    (Fin.cases (by simpa [Sigma.Reindexing.rule] using hA)
      (Fin.cases (by simpa [Sigma.Reindexing.rule] using hB)
        (Fin.cases (by simpa [Sigma.Reindexing.rule] using hs) (fun j => nomatch j))))
  simpa [Sigma.Reindexing.rule] using out

private def liftTruncation {W : Type} (e : Truncation.Expression W) : Expression W :=
  ((((e.inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private def liftTruncationJudgment {W : Type} (e : Truncation.Judgment W) : Judgment W :=
  ((((e.inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature

@[local simp] private theorem liftTruncation_prop (a b : Truncation.Expression V) :
    liftTruncationJudgment (Truncation.proposition a b) = Finite.Syntax.proposition (liftTruncation a) (liftTruncation b) := by
  simp only [liftTruncationJudgment, liftTruncation, Truncation.proposition, Finite.Syntax.proposition, Atom.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_substitution (a b c : Truncation.Expression V) :
    liftTruncationJudgment (Truncation.Reindexing.substitution a b c) = substitution (liftTruncation a) (liftTruncation b) (liftTruncation c) := by
  simp only [liftTruncationJudgment, liftTruncation, Truncation.Reindexing.substitution, substitution, Atom.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_subTy (a b : Truncation.Expression V) :
    liftTruncation (Truncation.Reindexing.subTy a b) = subTy (liftTruncation a) (liftTruncation b) := by
  simp only [liftTruncation, Truncation.Reindexing.subTy, subTy, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftTruncation_var {W : Type} (v : W) : liftTruncation (Term.var v) = Term.var v := rfl

private def truncationStable (ax : Truncation.Reindexing.Axiom) (ρ : Fin (Truncation.Reindexing.rule ax).parameterCount → Expression V)
    (h : ∀ j, Derivation theory Ω ((liftTruncationJudgment ((Truncation.Reindexing.rule ax).premise j)).subst ρ)) :
    Derivation theory Ω ((liftTruncationJudgment (Truncation.Reindexing.rule ax).conclusion).subst ρ) :=
  Derivation.rule (T := theory) (.inr (.localLogic (.proposition (.predicateCode (.truncation ax))))) ρ h

def propositionSub (hA : PropTy (Ω := Ω) Γ A) (hs : Sub (Ω := Ω) Δ Γ σ) :
    PropTy (Ω := Ω) Δ (subTy A σ) := by
  have out := truncationStable (Ω := Ω) .propositionSub ![Γ,A,Δ,σ]
    (Fin.cases (by simpa [Truncation.Reindexing.rule, Truncation.Reindexing.propositionSubRule] using hA)
      (Fin.cases (by simpa [Truncation.Reindexing.rule, Truncation.Reindexing.propositionSubRule] using hs) (fun j => nomatch j)))
  simpa [Truncation.Reindexing.rule, Truncation.Reindexing.propositionSubRule] using out

private abbrev framePremises : List (Sigma.Judgment (Fin 5)) :=
  [Sigma.family (.var 0) (.var 1), Sigma.family (.var 0) (.var 2),
   Sigma.term (Sigma.extend (.var 0) (.var 1))
     (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3),
   Sigma.term (.var 0) (.var 2) (.var 4)]

private def frameHyp (j : Fin 4) : Derivation Sigma.theory framePremises framePremises[(j : Nat)] :=
  .hypothesis (List.getElem_mem j.isLt)

private def frameBody : Sigma.Ty (Ω := framePremises) (Sigma.extend (.var 0) (.var 1))
    (Sigma.InjectiveFiber.fiberBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) :=
  Sigma.InjectiveFiber.fiberBodyType (frameHyp 0) (frameHyp 1) (frameHyp 2) (frameHyp 3)
private def frameFiber : Sigma.Ty (Ω := framePremises) (.var 0)
    (Sigma.InjectiveFiber.fiber (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) :=
  Sigma.Ty.sigma (frameHyp 0) frameBody
private def frameBase : Sigma.Sub (Ω := framePremises)
    (Sigma.InjectiveFiber.fiberPairContext (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (.var 0)
    (Sigma.InjectiveFiber.fiberPairBase (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) :=
  Sigma.InjectiveFiber.genericBaseSub frameFiber
private def frameLift : Sigma.Sub (Ω := framePremises)
    (Sigma.extend (Sigma.InjectiveFiber.fiberPairContext (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
      (Sigma.InjectiveFiber.pulledFiberFirst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))
    (Sigma.extend (.var 0) (.var 1))
    (Sigma.InjectiveFiber.lift (Sigma.InjectiveFiber.fiberPairContext (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (.var 1)
      (Sigma.InjectiveFiber.fiberPairBase (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) :=
  Sigma.InjectiveFiber.liftSub (frameHyp 0) frameBase

private def instantiateFrame {out : Sigma.Judgment (Fin 5)} (proof : Derivation Sigma.theory framePremises out)
    (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e) (hi : Tm (Ω := Ω) Γ C i) :
    Derivation theory Ω ((liftSigmaJudgment out).subst ![Γ,A,C,e,i]) := by
  apply fromSigma proof ![Γ,A,C,e,i]
  intro q hq
  classical
  by_cases eqn : q = framePremises[0]
  · subst q
    simpa [framePremises] using hA
  by_cases eqn : q = framePremises[1]
  · subst q
    simpa [framePremises] using hC
  by_cases eqn : q = framePremises[2]
  · subst q
    simpa [framePremises] using he
  by_cases eqn : q = framePremises[3]
  · subst q
    simpa [framePremises] using hi
  exact False.elim (by simp_all [framePremises])

def fiberBodyType (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e) (hi : Tm (Ω := Ω) Γ C i) :
    Ty (Ω := Ω) (extend Γ A) (fiberBody Γ A C e i) := by
  simpa using instantiateFrame frameBody hA hC he hi

def fiberType (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e) (hi : Tm (Ω := Ω) Γ C i) :
    Ty (Ω := Ω) Γ (fiber Γ A C e i) := by
  simpa using instantiateFrame frameFiber hA hC he hi

def fiberBaseSub (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e) (hi : Tm (Ω := Ω) Γ C i) :
    Sub (Ω := Ω) (fiberPairContext Γ A C e i) Γ (fiberPairBase Γ A C e i) := by
  simpa using instantiateFrame frameBase hA hC he hi

def fiberLiftSub (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e) (hi : Tm (Ω := Ω) Γ C i) :
    Sub (Ω := Ω) (extend (fiberPairContext Γ A C e i) (pulledFiberFirst Γ A C e i))
      (extend Γ A) (lift (fiberPairContext Γ A C e i) A (fiberPairBase Γ A C e i)) := by
  simpa using instantiateFrame frameLift hA hC he hi


abbrev pi (A B : Expression V) := Finite.Syntax.pi A B
abbrev witness (A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inr .witness)))) ![A]
abbrev lam (A B t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inr .lam))))))) ![A,B,t]
abbrev unlam (A B t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inr .unlam))))))) ![A,B,t]
abbrev trunc (A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inr .trunc)))))) ![A]
abbrev eliminate (A B t : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inr .eliminate)))))) ![A,B,t]
abbrev isPropType (Γ A : Expression V) := pi A (pi (duplicate Γ A) (pairwiseBody Γ A))
abbrev abstractPairwise (Γ A d : Expression V) := lam A (pi (duplicate Γ A) (pairwiseBody Γ A)) (lam (duplicate Γ A) (pairwiseBody Γ A) d)
abbrev openWitness (Γ A f : Expression V) := unlam (duplicate Γ A) (pairwiseBody Γ A) (unlam A (pi (duplicate Γ A) (pairwiseBody Γ A)) f)

private def fromProposition {k : Nat} {prem : List (Proposition.Judgment (Fin k))} {out : Proposition.Judgment (Fin k)}
    (proof : Derivation Proposition.theory prem out) (ρ : Fin k → Expression V)
    (h : ∀ q ∈ prem, Derivation theory Ω ((liftPropositionJudgment q).subst ρ)) :
    Derivation theory Ω ((liftPropositionJudgment out).subst ρ) := by
  have e := ((proof.inl IndexedBase.rule).inl LocalLogic.rule).inl Finite.rule
  have e' : Derivation Finite.theory (prem.map liftPropositionJudgment) (liftPropositionJudgment out) := by
    convert e using 1
    all_goals try simp only [List.map_map]
    all_goals rfl
  have retained := Finite.Reindexing.retain.transport e'
  let rule : Rule Finite.signature := {
    parameterCount := k, hypotheses := prem.length,
    premise := fun j => liftPropositionJudgment prem[(j : Nat)], conclusion := liftPropositionJudgment out }
  have cert : Derivation theory (List.ofFn rule.premise) rule.conclusion := by
    simpa only [rule, List.ofFn_getElem_eq_map] using retained
  exact Derivation.instantiateRule (r := rule) cert ρ (fun j => h _ (List.getElem_mem j.isLt))
@[local simp] private theorem liftProposition_family (a0 a1 : Proposition.Expression V) :
    liftPropositionJudgment (Proposition.Syntax.family a0 a1) = family (liftProposition a0) (liftProposition a1) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.family, family, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_term (a0 a1 a2 : Proposition.Expression V) :
    liftPropositionJudgment (Proposition.Syntax.term a0 a1 a2) = term (liftProposition a0) (liftProposition a1) (liftProposition a2) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.term, term, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_proposition (a0 a1 : Proposition.Expression V) :
    liftPropositionJudgment (Proposition.Syntax.proposition a0 a1) = Finite.Syntax.proposition (liftProposition a0) (liftProposition a1) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.proposition, Finite.Syntax.proposition, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_extend (a0 a1 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.extend a0 a1) = extend (liftProposition a0) (liftProposition a1) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.extend, extend, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_weaken (a0 a1 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.weaken a0 a1) = weaken (liftProposition a0) (liftProposition a1) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.weaken, weaken, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_subTy (a0 a1 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.subTy a0 a1) = subTy (liftProposition a0) (liftProposition a1) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.subTy, subTy, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_subTm (a0 a1 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.subTm a0 a1) = subTm (liftProposition a0) (liftProposition a1) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.subTm, subTm, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_generic (a0 a1 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.generic a0 a1) = generic (liftProposition a0) (liftProposition a1) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.generic, generic, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_identity (a0 a1 a2 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.identity a0 a1 a2) = identity (liftProposition a0) (liftProposition a1) (liftProposition a2) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.identity, identity, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_pi (a0 a1 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.pi a0 a1) = pi (liftProposition a0) (liftProposition a1) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.pi, pi, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_pi {W : Type} (a0 a1 : Expression V) (ρ : V → Expression W) :
    (pi a0 a1).subst ρ = pi (a0.subst ρ) (a1.subst ρ) := by
  simp only [pi, Finite.Syntax.pi, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_witness (a0 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.witness a0) = witness (liftProposition a0) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.witness, witness, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_witness {W : Type} (a0 : Expression V) (ρ : V → Expression W) :
    (witness a0).subst ρ = witness (a0.subst ρ) := by
  simp only [witness, Finite.Syntax.pi, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_trunc (a0 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.trunc a0) = trunc (liftProposition a0) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.trunc, trunc, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_trunc {W : Type} (a0 : Expression V) (ρ : V → Expression W) :
    (trunc a0).subst ρ = trunc (a0.subst ρ) := by
  simp only [trunc, Finite.Syntax.pi, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_eliminate (a0 a1 a2 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.eliminate a0 a1 a2) = eliminate (liftProposition a0) (liftProposition a1) (liftProposition a2) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.eliminate, eliminate, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_eliminate {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (eliminate a0 a1 a2).subst ρ = eliminate (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [eliminate, Finite.Syntax.pi, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_lam (a0 a1 a2 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.lam a0 a1 a2) = lam (liftProposition a0) (liftProposition a1) (liftProposition a2) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.lam, lam, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_lam {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (lam a0 a1 a2).subst ρ = lam (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [lam, Finite.Syntax.pi, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_unlam (a0 a1 a2 : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.unlam a0 a1 a2) = unlam (liftProposition a0) (liftProposition a1) (liftProposition a2) := by
  simp only [liftPropositionJudgment, liftProposition, Proposition.Syntax.unlam, unlam, Atom.inl, Term.inl]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem subst_unlam {W : Type} (a0 a1 a2 : Expression V) (ρ : V → Expression W) :
    (unlam a0 a1 a2).subst ρ = unlam (a0.subst ρ) (a1.subst ρ) (a2.subst ρ) := by
  simp only [unlam, Finite.Syntax.pi, Term.subst, Term.app, FinitaryTerm.bind]
  congr 1
  funext j
  fin_cases j <;> rfl
@[local simp] private theorem liftProposition_var {W : Type} (v : W) : liftProposition (Term.var v) = Term.var v := rfl
@[local simp] private theorem liftProposition_isPropType (g a : Proposition.Expression V) :
    liftProposition (Proposition.Syntax.isPropType g a) = isPropType (liftProposition g) (liftProposition a) := by
  simp [Proposition.Syntax.isPropType, Proposition.Syntax.body, Proposition.Syntax.duplicate, isPropType, pairwiseBody, duplicate]
@[local simp] private theorem subst_isPropType {W : Type} (g a : Expression V) (ρ : V → Expression W) :
    (isPropType g a).subst ρ = isPropType (g.subst ρ) (a.subst ρ) := by simp [isPropType]

private abbrev openingPremises : List (Proposition.Judgment (Fin 2)) := [Proposition.Syntax.proposition (.var 0) (.var 1)]
private def openingTemplate : Proposition.Pairwise.Tm (Ω := openingPremises)
    (Proposition.Syntax.pairwiseContext (.var 0) (.var 1)) (Proposition.Syntax.body (.var 0) (.var 1))
    (Proposition.Pairwise.openWitness (.var 0) (.var 1) (Proposition.Syntax.witness (.var 1))) :=
  Proposition.Pairwise.Tm.openWitness
    (Proposition.Authoring.family (.var 0) (.var 1) (.hypothesis (by simp [openingPremises])))
    (Proposition.Authoring.witness (.var 0) (.var 1) (.hypothesis (by simp [openingPremises])))

def propositionOpen (hA : PropTy (Ω := Ω) Γ A) :
    Tm (Ω := Ω) (pairwiseContext Γ A) (pairwiseBody Γ A) (openWitness Γ A (witness A)) := by
  have out := fromProposition (Ω := Ω) openingTemplate ![Γ,A] (by
    intro q hq
    have eqn : q = Proposition.Syntax.proposition (.var 0) (.var 1) := by simpa [openingPremises] using hq
    subst q
    simpa using hA)
  simpa [Proposition.Syntax.pairwiseContext, Proposition.Syntax.body, Proposition.Syntax.duplicate,
    Proposition.Pairwise.openWitness, pairwiseContext, pairwiseBody, duplicate, openWitness] using out

private abbrev abstractionPremises : List (Proposition.Judgment (Fin 3)) :=
  [Proposition.Syntax.family (.var 0) (.var 1),
   Proposition.Syntax.term (Proposition.Syntax.pairwiseContext (.var 0) (.var 1))
     (Proposition.Syntax.body (.var 0) (.var 1)) (.var 2)]
private def abstractionTemplate : Proposition.Pairwise.Tm (Ω := abstractionPremises) (.var 0)
    (Proposition.Syntax.isPropType (.var 0) (.var 1)) (Proposition.Pairwise.abstractPairwise (.var 0) (.var 1) (.var 2)) :=
  Proposition.Pairwise.Tm.abstractPairwise
    (.hypothesis (by simp [abstractionPremises])) (.hypothesis (by simp [abstractionPremises]))

def pairwiseAbstract (hA : Ty (Ω := Ω) Γ A) (ht : Tm (Ω := Ω) (pairwiseContext Γ A) (pairwiseBody Γ A) t) :
    Tm (Ω := Ω) Γ (isPropType Γ A) (abstractPairwise Γ A t) := by
  have out := fromProposition (Ω := Ω) abstractionTemplate ![Γ,A,t] (by
    intro q hq
    classical
    by_cases eqn : q = abstractionPremises[0]
    · subst q
      simpa [abstractionPremises] using hA
    by_cases eqn : q = abstractionPremises[1]
    · subst q
      simpa [abstractionPremises, Proposition.Syntax.pairwiseContext, Proposition.Syntax.body,
        Proposition.Syntax.duplicate, pairwiseContext, pairwiseBody, duplicate] using ht
    exact False.elim (by simp_all [abstractionPremises]))
  simpa [Proposition.Pairwise.abstractPairwise, Proposition.Syntax.body, Proposition.Syntax.duplicate,
    abstractPairwise, pairwiseBody, duplicate] using out

private abbrev witnessPremises : List (Proposition.Judgment (Fin 3)) :=
  [Proposition.Syntax.family (.var 0) (.var 1),
   Proposition.Syntax.term (.var 0) (Proposition.Syntax.isPropType (.var 0) (.var 1)) (.var 2)]
private def recognizeTemplate : Derivation Proposition.theory witnessPremises (Proposition.Syntax.proposition (.var 0) (.var 1)) :=
  Proposition.Authoring.recognize (.var 0) (.var 1) (.var 2)
    (.hypothesis (by simp [witnessPremises])) (.hypothesis (by simp [witnessPremises]))
private def recoverTemplate : Derivation Proposition.theory witnessPremises
    (Proposition.Syntax.term (Proposition.Syntax.extend (.var 0) (Proposition.Syntax.trunc (.var 1)))
      (Proposition.Syntax.subTy (.var 1) (Proposition.Syntax.weaken (.var 0) (Proposition.Syntax.trunc (.var 1))))
      (Proposition.Syntax.eliminate (.var 1) (.var 1) (Proposition.Syntax.generic (.var 0) (.var 1)))) :=
  Proposition.Authoring.recover (.var 0) (.var 1) (.var 2)
    (.hypothesis (by simp [witnessPremises])) (.hypothesis (by simp [witnessPremises]))

private def instantiateWitness {out : Proposition.Judgment (Fin 3)} (proof : Derivation Proposition.theory witnessPremises out)
    (hA : Ty (Ω := Ω) Γ A) (ht : Tm (Ω := Ω) Γ (isPropType Γ A) t) :
    Derivation theory Ω ((liftPropositionJudgment out).subst ![Γ,A,t]) := by
  apply fromProposition proof ![Γ,A,t]
  intro q hq
  classical
  by_cases eqn : q = witnessPremises[0]
  · subst q
    simpa [witnessPremises] using hA
  by_cases eqn : q = witnessPremises[1]
  · subst q
    simpa [witnessPremises] using ht
  exact False.elim (by simp_all [witnessPremises])

def recognize (hA : Ty (Ω := Ω) Γ A) (ht : Tm (Ω := Ω) Γ (isPropType Γ A) t) : PropTy (Ω := Ω) Γ A := by
  simpa using instantiateWitness recognizeTemplate hA ht

def recover (hA : Ty (Ω := Ω) Γ A) (ht : Tm (Ω := Ω) Γ (isPropType Γ A) t) :
    Tm (Ω := Ω) (extend Γ (trunc A)) (subTy A (weaken Γ (trunc A))) (eliminate A A (generic Γ A)) := by
  simpa using instantiateWitness recoverTemplate hA ht


@[local simp] private theorem subst_variable {W : Type} (v : V) (ρ : V → Expression W) :
    (Term.var v : Expression V).subst ρ = ρ v := rfl

private abbrev fiberProofPremises : List (Sigma.Judgment (Fin 7)) :=
  [Sigma.family (.var 0) (.var 1),
   Sigma.family (.var 0) (.var 2),
   Sigma.term (Sigma.extend (.var 0) (.var 1))
     (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3),
   Sigma.term (.var 0) (.var 2) (.var 4),
   Sigma.term (Sigma.InjectiveFiber.injectivityContext (.var 0) (.var 1) (.var 2) (.var 3))
     (Sigma.InjectiveFiber.injectivityBody (.var 0) (.var 1) (.var 2) (.var 3)) (.var 5),
   .eq (Sigma.subTy (Sigma.InjectiveFiber.fiber (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
       (Sigma.InjectiveFiber.fiberPairBase (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))
     (Sigma.sigma (Sigma.InjectiveFiber.pulledFiberFirst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
       (Sigma.InjectiveFiber.pulledFiberBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))),
   Sigma.term
     (Sigma.pairwiseContext
       (Sigma.extend (Sigma.InjectiveFiber.fiberPairContext (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
         (Sigma.InjectiveFiber.pulledFiberFirst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))
       (Sigma.InjectiveFiber.pulledFiberBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))
     (Sigma.pairwiseBody
       (Sigma.extend (Sigma.InjectiveFiber.fiberPairContext (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
         (Sigma.InjectiveFiber.pulledFiberFirst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)))
       (Sigma.InjectiveFiber.pulledFiberBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))) (.var 6)]
private def fiberProofHyp (j : Fin 7) : Derivation Sigma.theory fiberProofPremises fiberProofPremises[j.val] :=
  .hypothesis (List.getElem_mem j.isLt)
private def sourceFiberPairwise := Sigma.InjectiveFiber.fiberPairwiseOfReindexing
  (fiberProofHyp 0) (fiberProofHyp 1) (fiberProofHyp 2) (fiberProofHyp 3)
  (fiberProofHyp 4) (fiberProofHyp 5) (fiberProofHyp 6)

def fiberPairwise
    (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e)
    (hi : Tm (Ω := Ω) Γ C i)
    (hinj : Tm (Ω := Ω) (injectivityContext Γ A C e) (injectivityBody Γ A C e) d)
    (hSigma : Equal (Ω := Ω) (subTy (fiber Γ A C e i) (fiberPairBase Γ A C e i))
      (sigma (pulledFiberFirst Γ A C e i) (pulledFiberBody Γ A C e i)))
    (hprop : Tm (Ω := Ω)
      (pairwiseContext (extend (fiberPairContext Γ A C e i) (pulledFiberFirst Γ A C e i)) (pulledFiberBody Γ A C e i))
      (pairwiseBody (extend (fiberPairContext Γ A C e i) (pulledFiberFirst Γ A C e i)) (pulledFiberBody Γ A C e i)) q) :
    Σ t, Tm (Ω := Ω) (fiberPairContext Γ A C e i) (pairwiseBody Γ (fiber Γ A C e i)) t := by
  refine ⟨(liftSigma sourceFiberPairwise.1).subst ![Γ,A,C,e,i,d,q], ?_⟩
  have out := fromSigma (Ω := Ω) sourceFiberPairwise.2 ![Γ,A,C,e,i,d,q] (by
    intro j hj
    classical
    by_cases eqn : j = fiberProofPremises[0]
    · subst j
      simpa [fiberProofPremises] using hA
    by_cases eqn : j = fiberProofPremises[1]
    · subst j
      simpa [fiberProofPremises] using hC
    by_cases eqn : j = fiberProofPremises[2]
    · subst j
      simpa [fiberProofPremises] using he
    by_cases eqn : j = fiberProofPremises[3]
    · subst j
      simpa [fiberProofPremises] using hi
    by_cases eqn : j = fiberProofPremises[4]
    · subst j
      simpa [fiberProofPremises] using hinj
    by_cases eqn : j = fiberProofPremises[5]
    · subst j
      simpa [fiberProofPremises] using hSigma
    by_cases eqn : j = fiberProofPremises[6]
    · subst j
      simpa [fiberProofPremises] using hprop
    exact False.elim (by simp_all [fiberProofPremises]))
  simpa only [liftSigma_term, subst_term, liftSigma_fiberPairContext,
    liftSigma_pairwiseBody, liftSigma_fiber, liftSigma_var,
    subst_fiberPairContext, subst_pairwiseBody, subst_fiber, subst_variable,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] using out


end SquareKit.Internal.DependentJudgments.Finite.Fiber
