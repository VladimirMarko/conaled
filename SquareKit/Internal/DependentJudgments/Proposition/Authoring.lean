import SquareKit.Internal.DependentJudgments.Proposition.Theory
import SquareKit.GuardedRuleInterpretation

/-! Authors supply source typing and pairwise identity derivations to establish proposition judgments. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Authoring
variable {V : Type} {Ω : List (Judgment V)}
def recognize (Γ A t : Expression V)
    (hA : Derivation theory Ω (Syntax.family Γ A))
    (ht : Derivation theory Ω (Syntax.term Γ (Syntax.isPropType Γ A) t)) :
    Derivation theory Ω (Syntax.proposition Γ A) := by
  have d := Derivation.rule (T := theory) (Γ := Ω) (.inr .recognize) ![Γ,A,t]
    (Fin.cases (by simpa [theory, Theory.extend, rule] using hA) (fun i => Fin.cases (by simpa [theory, Theory.extend, rule] using ht) (fun j => Fin.elim0 j) i))
  simpa [theory, Theory.extend, rule] using d

def witness (Γ A : Expression V) (h : Derivation theory Ω (Syntax.proposition Γ A)) :
    Derivation theory Ω (Syntax.term Γ (Syntax.isPropType Γ A) (Syntax.witness A)) :=
  by
    have d := Derivation.rule (T := theory) (Γ := Ω) (.inr .witness) ![Γ,A] (Fin.cases (by simpa [theory, Theory.extend, rule] using h) (fun j => Fin.elim0 j))
    simpa [theory, Theory.extend, rule] using d

def family (Γ A : Expression V) (h : Derivation theory Ω (Syntax.proposition Γ A)) :
    Derivation theory Ω (Syntax.family Γ A) :=
  by
    have d := Derivation.rule (T := theory) (Γ := Ω) (.inr .family) ![Γ,A] (Fin.cases (by simpa [theory, Theory.extend, rule] using h) (fun j => Fin.elim0 j))
    simpa [theory, Theory.extend, rule] using d

def pi (Γ A D : Expression V) (hA : Derivation theory Ω (Syntax.family Γ A))
    (hD : Derivation theory Ω (Syntax.proposition (Syntax.extend Γ A) D)) :
    Derivation theory Ω (Syntax.proposition Γ (Syntax.pi A D)) :=
  by
    have d := Derivation.rule (T := theory) (Γ := Ω) (.inr .pi) ![Γ,A,D] (Fin.cases (by simpa [theory, Theory.extend, rule] using hA) (fun i => Fin.cases (by simpa [theory, Theory.extend, rule] using hD) (fun j => Fin.elim0 j) i))
    simpa [theory, Theory.extend, rule] using d
def generic (Γ A : Expression V) (hA : Derivation theory Ω (Syntax.family Γ A)) :
    Derivation theory Ω (Syntax.term (Syntax.extend Γ A) (Syntax.subTy A (Syntax.weaken Γ A)) (Syntax.generic Γ A)) := by
  have d := Derivation.rule (T := theory) (Γ := Ω)
    (.inl (.inl (.inl (.inl (.inl (.inl .generic)))))) ![Γ,A]
    (Fin.cases (by
      convert hA using 1
      simp [theory, PredicateCode.theory, Truncation.theory, Pi.theory, Sigma.theory,
        Contextual.theory, Theory.extend, comprehensionTheory, genericRule, DependentJudgments.familySchema,
        Rule.inl, Atom.inl, Atom.subst, Term.subst,
        DependentJudgments.family, Syntax.family]
      funext i
      fin_cases i <;> rfl)
      (fun i => nomatch i))
  convert d using 1
  simp [theory, PredicateCode.theory, Truncation.theory, Pi.theory, Sigma.theory,
    Contextual.theory, Theory.extend, comprehensionTheory, genericRule, DependentJudgments.familySchema,
    Rule.inl, Atom.inl, Atom.subst, Term.subst,
    DependentJudgments.term, DependentJudgments.extend, DependentJudgments.subTy,
    DependentJudgments.weaken, DependentJudgments.generic, apply2,
    Syntax.term,Syntax.extend,Syntax.subTy,Syntax.weaken,Syntax.generic]
  funext i
  fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Term.inl, FinitaryTerm.bind]
  all_goals repeat' first | rfl | (funext j; fin_cases j) | apply congrArg (Term.app (S := signature) _)

def recover (Γ A t : Expression V)
    (hA : Derivation theory Ω (Syntax.family Γ A))
    (ht : Derivation theory Ω (Syntax.term Γ (Syntax.isPropType Γ A) t)) :
    Derivation theory Ω
      (Syntax.term (Syntax.extend Γ (Syntax.trunc A))
        (Syntax.subTy A (Syntax.weaken Γ (Syntax.trunc A)))
        (Syntax.eliminate A A (Syntax.generic Γ A))) := by
  have hp := recognize Γ A t hA ht
  have hq := generic Γ A hA
  have d := Derivation.rule (T := theory) (Γ := Ω) (.inl (.inl (.inr .eliminate)))
    ![Γ,A,A,Syntax.generic Γ A]
    (Fin.cases (by
      convert hA using 1
      simp [theory, PredicateCode.theory, Truncation.theory,
        Theory.extend, Truncation.rule, Truncation.eliminationRule, Truncation.eliminationSchema,
        Rule.inl, Atom.inl, Atom.subst, Term.subst,
        Truncation.family, Syntax.family]
      funext i; fin_cases i <;> rfl)
    (Fin.cases (by
      convert hA using 1
      simp [theory, PredicateCode.theory, Truncation.theory,
        Theory.extend, Truncation.rule, Truncation.eliminationRule, Truncation.eliminationSchema,
        Rule.inl, Atom.inl, Atom.subst, Term.subst,
        Truncation.family, Syntax.family]
      funext i; fin_cases i <;> rfl)
    (Fin.cases (by
      convert hp using 1
      simp [theory, PredicateCode.theory, Truncation.theory,
        Theory.extend, Truncation.rule, Truncation.eliminationRule, Truncation.eliminationSchema,
        Rule.inl, Atom.inl, Atom.subst, Term.subst,
        Truncation.proposition, Syntax.proposition]
      funext i; fin_cases i <;> rfl)
    (Fin.cases (by
      convert hq using 1
      simp [theory, PredicateCode.theory, Truncation.theory,
        Theory.extend, Truncation.rule, Truncation.eliminationRule, Truncation.eliminationSchema,
        Rule.inl, Atom.inl, Atom.subst, Term.subst,
        Truncation.term, Truncation.extend, Truncation.subTy, Truncation.weaken,
        Syntax.term,Syntax.extend,Syntax.subTy,Syntax.weaken]
      funext i; fin_cases i
      all_goals repeat' first | rfl | (funext j; fin_cases j) | apply congrArg (Term.app (S := signature) _))
    (fun i => nomatch i)))))
  convert d using 1
  simp [theory, PredicateCode.theory, Truncation.theory,
    Theory.extend, Truncation.rule, Truncation.eliminationRule, Truncation.eliminationSchema,
    Rule.inl, Atom.inl, Atom.subst, Term.subst,
    Truncation.term,Truncation.extend,Truncation.subTy,Truncation.weaken,Truncation.trunc,Truncation.eliminate,
    Syntax.term,Syntax.extend,Syntax.subTy,Syntax.weaken,Syntax.trunc,Syntax.eliminate]
  funext i; fin_cases i
  all_goals repeat' first | rfl | (funext j; fin_cases j) | apply congrArg (Term.app (S := signature) _)
end Authoring


abbrev recoveryAssumptions : List (Judgment (Fin 3)) :=
  [Syntax.family (.var 0) (.var 1),
   Syntax.term (.var 0) (Syntax.isPropType (.var 0) (.var 1)) (.var 2)]
abbrev recoveryConclusion : Judgment (Fin 3) :=
  Syntax.term (Syntax.extend (.var 0) (Syntax.trunc (.var 1)))
    (Syntax.subTy (.var 1) (Syntax.weaken (.var 0) (Syntax.trunc (.var 1))))
    (Syntax.eliminate (.var 1) (.var 1) (Syntax.generic (.var 0) (.var 1)))
def recoveryDerivation : Derivation theory recoveryAssumptions recoveryConclusion :=
  Authoring.recover (.var 0) (.var 1) (.var 2)
    (.hypothesis (by simp [recoveryAssumptions]))
    (.hypothesis (by simp [recoveryAssumptions]))
end SquareKit.Internal.DependentJudgments.Proposition
