import SquareKit.Internal.DependentJudgments.Proposition.Theory

/-! Guarded access to the structural model's chosen base and indexed family. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.IndexedBase
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
inductive Operation where | base | fiber deriving DecidableEq
def extraSignature : Signature where
  Operation := Operation
  arity _ := 1
  Predicate := Empty
  arguments := Empty.elim
abbrev signature := Proposition.signature.sum extraSignature
abbrev Expression (V : Type) := Term signature V
abbrev Judgment (V : Type) := Atom signature V
namespace Syntax
variable {V : Type}
abbrev context (Γ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl .context))))))) ![Γ]
abbrev family (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl .family))))))) ![Γ,A]
abbrev term (Γ A t : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl .term))))))) ![Γ,A,t]
abbrev substitution (Δ Γ σ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl .substitution))))))) ![Δ,Γ,σ]
abbrev subTy (A σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTy))))))) ![A,σ]
abbrev subTm (t σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTm))))))) ![t,σ]
abbrev base (Γ : Expression V) : Expression V := .app (.inr .base) ![Γ]
abbrev fiber (n : Expression V) : Expression V := .app (.inr .fiber) ![n]
end Syntax
abbrev baseRule : Rule signature where
  parameterCount := 1
  hypotheses := 1
  premise := ![Syntax.context (.var 0)]
  conclusion := Syntax.family (.var 0) (Syntax.base (.var 0))
abbrev fiberRule : Rule signature where
  parameterCount := 2
  hypotheses := 1
  premise := ![Syntax.term (.var 0) (Syntax.base (.var 0)) (.var 1)]
  conclusion := Syntax.family (.var 0) (Syntax.fiber (.var 1))
abbrev baseSubRule : Rule signature where
  parameterCount := 3
  hypotheses := 1
  premise := ![Syntax.substitution (.var 1) (.var 0) (.var 2)]
  conclusion := .eq (Syntax.subTy (Syntax.base (.var 0)) (.var 2)) (Syntax.base (.var 1))
abbrev fiberSubRule : Rule signature where
  parameterCount := 4
  hypotheses := 2
  premise := ![Syntax.term (.var 0) (Syntax.base (.var 0)) (.var 1),Syntax.substitution (.var 2) (.var 0) (.var 3)]
  conclusion := .eq (Syntax.subTy (Syntax.fiber (.var 1)) (.var 3)) (Syntax.fiber (Syntax.subTm (.var 1) (.var 3)))


end SquareKit.Internal.DependentJudgments.IndexedBase
