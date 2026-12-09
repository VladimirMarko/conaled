import SquareKit.Internal.DependentJudgments.PredicateCode.Theory

/-! Source syntax for proposition witnesses and their recognition. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Proposition
open GuardedTheory PathTransport.Typed
universe u
open GuardedTheory
inductive Operation where | witness deriving DecidableEq
def extraSignature : Signature where
  Operation := Operation
  arity _ := 1
  Predicate := Empty
  arguments := Empty.elim
abbrev signature := PredicateCode.signature.sum extraSignature
abbrev Expression (V : Type) := Term signature V
abbrev Judgment (V : Type) := Atom signature V
namespace Syntax
variable {V : Type}
abbrev family (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl .family)))))) ![Γ,A]
abbrev term (Γ A t : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl .term)))))) ![Γ,A,t]
abbrev proposition (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inr .proposition))) ![Γ,A]
abbrev extend (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .extend)))))) ![Γ,A]
abbrev weaken (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .weaken)))))) ![Γ,A]
abbrev subTy (A σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .subTy)))))) ![A,σ]
abbrev subTm (t σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .subTm)))))) ![t,σ]
abbrev generic (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl .generic)))))) ![Γ,A]
abbrev identity (A x y : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inr .identity)))))) ![A,x,y]
abbrev pi (A B : Expression V) : Expression V := .app (.inl (.inl (.inl (.inr .pi)))) ![A,B]
abbrev witness (A : Expression V) : Expression V := .app (.inr .witness) ![A]
abbrev duplicate (Γ A : Expression V) := subTy A (weaken Γ A)
abbrev body (Γ A : Expression V) :=
  identity (subTy (duplicate Γ A) (weaken (extend Γ A) (duplicate Γ A)))
    (subTm (generic Γ A) (weaken (extend Γ A) (duplicate Γ A)))
    (generic (extend Γ A) (duplicate Γ A))
abbrev isPropType (Γ A : Expression V) := pi A (pi (duplicate Γ A) (body Γ A))

variable {W : Type}
@[simp] theorem subst_var (v : V) (σ : V → Expression W) :
    (Term.var v : Expression V).subst σ = σ v := rfl
@[simp] theorem subst_family (a0 a1 : Expression V) (σ : V → Expression W) :
    (family a0 a1).subst σ = family (a0.subst σ) (a1.subst σ) := by
  apply congrArg (Atom.pred (S := signature) (.inl (.inl (.inl (.inl (.inl (.inl .family)))))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_term (a0 a1 a2 : Expression V) (σ : V → Expression W) :
    (term a0 a1 a2).subst σ = term (a0.subst σ) (a1.subst σ) (a2.subst σ) := by
  apply congrArg (Atom.pred (S := signature) (.inl (.inl (.inl (.inl (.inl (.inl .term)))))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_proposition (a0 a1 : Expression V) (σ : V → Expression W) :
    (proposition a0 a1).subst σ = proposition (a0.subst σ) (a1.subst σ) := by
  apply congrArg (Atom.pred (S := signature) (.inl (.inl (.inr .proposition))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_extend (a0 a1 : Expression V) (σ : V → Expression W) :
    (extend a0 a1).subst σ = extend (a0.subst σ) (a1.subst σ) := by
  apply congrArg (Term.app (S := signature) (.inl (.inl (.inl (.inl (.inl (.inl .extend)))))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_weaken (a0 a1 : Expression V) (σ : V → Expression W) :
    (weaken a0 a1).subst σ = weaken (a0.subst σ) (a1.subst σ) := by
  apply congrArg (Term.app (S := signature) (.inl (.inl (.inl (.inl (.inl (.inl .weaken)))))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_subTy (a0 a1 : Expression V) (σ : V → Expression W) :
    (subTy a0 a1).subst σ = subTy (a0.subst σ) (a1.subst σ) := by
  apply congrArg (Term.app (S := signature) (.inl (.inl (.inl (.inl (.inl (.inl .subTy)))))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_subTm (a0 a1 : Expression V) (σ : V → Expression W) :
    (subTm a0 a1).subst σ = subTm (a0.subst σ) (a1.subst σ) := by
  apply congrArg (Term.app (S := signature) (.inl (.inl (.inl (.inl (.inl (.inl .subTm)))))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_generic (a0 a1 : Expression V) (σ : V → Expression W) :
    (generic a0 a1).subst σ = generic (a0.subst σ) (a1.subst σ) := by
  apply congrArg (Term.app (S := signature) (.inl (.inl (.inl (.inl (.inl (.inl .generic)))))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_identity (a0 a1 a2 : Expression V) (σ : V → Expression W) :
    (identity a0 a1 a2).subst σ = identity (a0.subst σ) (a1.subst σ) (a2.subst σ) := by
  apply congrArg (Term.app (S := signature) (.inl (.inl (.inl (.inl (.inl (.inr .identity)))))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_pi (a0 a1 : Expression V) (σ : V → Expression W) :
    (pi a0 a1).subst σ = pi (a0.subst σ) (a1.subst σ) := by
  apply congrArg (Term.app (S := signature) (.inl (.inl (.inl (.inr .pi)))))
  funext i
  fin_cases i <;> rfl
@[simp] theorem subst_witness (a0 : Expression V) (σ : V → Expression W) :
    (witness a0).subst σ = witness (a0.subst σ) := by
  apply congrArg (Term.app (S := signature) (.inr .witness))
  funext i
  fin_cases i; rfl
@[simp] theorem subst_isPropType (Γ A : Expression V) (σ : V → Expression W) :
    (Syntax.isPropType Γ A).subst σ = Syntax.isPropType (Γ.subst σ) (A.subst σ) := by
  simp [Syntax.isPropType, Syntax.duplicate, Syntax.body]
abbrev trunc (A : Expression V) : Expression V := .app (.inl (.inl (.inr .trunc))) ![A]
abbrev eliminate (A B t : Expression V) : Expression V := .app (.inl (.inl (.inr .eliminate))) ![A,B,t]
end Syntax
section Rules
open Syntax
abbrev witnessRule : Rule signature where
  parameterCount := 2
  hypotheses := 1
  premise := ![Syntax.proposition (.var 0) (.var 1)]
  conclusion := Syntax.term (.var 0) (Syntax.isPropType (.var 0) (.var 1)) (Syntax.witness (.var 1))
abbrev recognizeRule : Rule signature where
  parameterCount := 3
  hypotheses := 2
  premise := ![Syntax.family (.var 0) (.var 1),Syntax.term (.var 0) (Syntax.isPropType (.var 0) (.var 1)) (.var 2)]
  conclusion := Syntax.proposition (.var 0) (.var 1)
abbrev familyRule : Rule signature where
  parameterCount := 2
  hypotheses := 1
  premise := ![Syntax.proposition (.var 0) (.var 1)]
  conclusion := Syntax.family (.var 0) (.var 1)
abbrev piRule : Rule signature where
  parameterCount := 3
  hypotheses := 2
  premise := ![Syntax.family (.var 0) (.var 1),Syntax.proposition (Syntax.extend (.var 0) (.var 1)) (.var 2)]
  conclusion := Syntax.proposition (.var 0) (Syntax.pi (.var 1) (.var 2))
end Rules
end SquareKit.Internal.DependentJudgments.Proposition
