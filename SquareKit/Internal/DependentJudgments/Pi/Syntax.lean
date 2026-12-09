import SquareKit.Internal.DependentJudgments.Sigma.Theory

/-! Guarded dependent-function syntax extends the contextual sum language. -/
namespace SquareKit.Internal.DependentJudgments.Pi
open GuardedTheory PathTransport.Typed
universe u
inductive Operation where
  | pi | lam | unlam
  deriving DecidableEq
abbrev Operation.arity : Operation → Nat | .pi => 2 | _ => 3
def extraSignature : Signature where
  Operation := Operation
  arity := Operation.arity
  Predicate := Empty
  arguments := Empty.elim
abbrev signature := Sigma.signature.sum extraSignature
abbrev Expression (V : Type) := Term signature V
abbrev Judgment (V : Type) := Atom signature V
variable {V : Type}
abbrev family (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inl .family))) ![Γ, A]
abbrev term (Γ A t : Expression V) : Judgment V := .pred (.inl (.inl (.inl .term))) ![Γ, A, t]
abbrev extend (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl .extend))) ![Γ, A]
abbrev pi (A B : Expression V) : Expression V := .app (.inr .pi) ![A, B]
abbrev lam (A B t : Expression V) : Expression V := .app (.inr .lam) ![A, B, t]
abbrev unlam (A B t : Expression V) : Expression V := .app (.inr .unlam) ![A, B, t]

abbrev formationRule : Rule signature where
  parameterCount := 3
  hypotheses := 2
  premise := ![family (.var 0) (.var 1), family (extend (.var 0) (.var 1)) (.var 2)]
  conclusion := family (.var 0) (pi (.var 1) (.var 2))
abbrev branchSchema (out : Judgment (Fin 4)) : Rule signature where
  parameterCount := 4
  hypotheses := 3
  premise := ![family (.var 0) (.var 1), family (extend (.var 0) (.var 1)) (.var 2),
    term (extend (.var 0) (.var 1)) (.var 2) (.var 3)]
  conclusion := out
abbrev functionSchema (out : Judgment (Fin 4)) : Rule signature where
  parameterCount := 4
  hypotheses := 3
  premise := ![family (.var 0) (.var 1), family (extend (.var 0) (.var 1)) (.var 2),
    term (.var 0) (pi (.var 1) (.var 2)) (.var 3)]
  conclusion := out
abbrev lamRule := branchSchema (term (.var 0) (pi (.var 1) (.var 2)) (lam (.var 1) (.var 2) (.var 3)))
abbrev unlamRule := functionSchema (term (extend (.var 0) (.var 1)) (.var 2) (unlam (.var 1) (.var 2) (.var 3)))
abbrev betaRule := branchSchema (.eq (unlam (.var 1) (.var 2) (lam (.var 1) (.var 2) (.var 3))) (.var 3))
abbrev etaRule := functionSchema (.eq (lam (.var 1) (.var 2) (unlam (.var 1) (.var 2) (.var 3))) (.var 3))

end SquareKit.Internal.DependentJudgments.Pi
