import SquareKit.Internal.DependentJudgments.Pi.Theory

/-! Truncation source syntax keeps the proposition premise on elimination. -/
namespace SquareKit.Internal.DependentJudgments.Truncation
open GuardedTheory PathTransport.Typed
universe u
inductive Operation where
  | trunc | intro | eliminate
  deriving DecidableEq
abbrev Operation.arity : Operation → Nat | .eliminate => 3 | _ => 1
inductive Predicate where
  | proposition
  deriving DecidableEq
def extraSignature : Signature where
  Operation := Operation
  arity := Operation.arity
  Predicate := Predicate
  arguments _ := 2
abbrev signature := Pi.signature.sum extraSignature
abbrev Expression (V : Type) := Term signature V
abbrev Judgment (V : Type) := Atom signature V
variable {V : Type}
abbrev family (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl .family)))) ![Γ, A]
abbrev term (Γ A t : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl .term)))) ![Γ, A, t]
abbrev proposition (Γ A : Expression V) : Judgment V := .pred (.inr .proposition) ![Γ, A]
abbrev substitution (Δ Γ σ : Expression V) : Judgment V :=
  .pred (.inl (.inl (.inl (.inl .substitution)))) ![Δ, Γ, σ]
abbrev extend (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl .extend)))) ![Γ, A]
abbrev weaken (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl .weaken)))) ![Γ, A]
abbrev subTy (A σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl .subTy)))) ![A, σ]
abbrev subTm (t σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl .subTm)))) ![t, σ]
abbrev comp (σ τ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl .comp)))) ![σ, τ]
abbrev trunc (A : Expression V) : Expression V := .app (.inr .trunc) ![A]
abbrev introMap (A : Expression V) : Expression V := .app (.inr .intro) ![A]
abbrev eliminate (A B t : Expression V) : Expression V := .app (.inr .eliminate) ![A, B, t]
abbrev familySchema (out : Judgment (Fin 2)) : Rule signature where
  parameterCount := 2
  hypotheses := 1
  premise := ![family (.var 0) (.var 1)]
  conclusion := out
abbrev formationRule := familySchema (family (.var 0) (trunc (.var 1)))
abbrev propositionRule := familySchema (proposition (.var 0) (trunc (.var 1)))
abbrev introRule := familySchema
  (substitution (extend (.var 0) (.var 1)) (extend (.var 0) (trunc (.var 1))) (introMap (.var 1)))
abbrev introOverRule := familySchema
  (.eq (comp (weaken (.var 0) (trunc (.var 1))) (introMap (.var 1)))
    (weaken (.var 0) (.var 1)))
abbrev eliminationSchema (out : Judgment (Fin 4)) : Rule signature where
  parameterCount := 4
  hypotheses := 4
  premise := ![family (.var 0) (.var 1), family (.var 0) (.var 2), proposition (.var 0) (.var 2),
    term (extend (.var 0) (.var 1)) (subTy (.var 2) (weaken (.var 0) (.var 1))) (.var 3)]
  conclusion := out
abbrev eliminationRule := eliminationSchema
  (term (extend (.var 0) (trunc (.var 1))) (subTy (.var 2) (weaken (.var 0) (trunc (.var 1))))
    (eliminate (.var 1) (.var 2) (.var 3)))
abbrev betaRule := eliminationSchema
  (.eq (subTm (eliminate (.var 1) (.var 2) (.var 3)) (introMap (.var 1))) (.var 3))

end SquareKit.Internal.DependentJudgments.Truncation
