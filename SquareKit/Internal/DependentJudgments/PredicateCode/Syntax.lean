import SquareKit.Internal.DependentJudgments.Truncation.Theory

/-! Source abstraction and decoding of arbitrary dependent predicate codes. -/
namespace SquareKit.Internal.DependentJudgments.PredicateCode
open GuardedTheory PathTransport.Typed
universe u
inductive Operation where
  | codes | holds | collect
  deriving DecidableEq
abbrev Operation.arity : Operation → Nat | .codes => 1 | _ => 2
def extraSignature : Signature where
  Operation := Operation
  arity := Operation.arity
  Predicate := Empty
  arguments := Empty.elim
abbrev signature := Truncation.signature.sum extraSignature
abbrev Expression (V : Type) := Term signature V
abbrev Judgment (V : Type) := Atom signature V
variable {V : Type}
abbrev family (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl .family))))) ![Γ, A]
abbrev term (Γ A t : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl .term))))) ![Γ, A, t]
abbrev proposition (Γ A : Expression V) : Judgment V := .pred (.inl (.inr .proposition)) ![Γ, A]
abbrev extend (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl .extend))))) ![Γ, A]
abbrev trunc (A : Expression V) : Expression V := .app (.inl (.inr .trunc)) ![A]
abbrev codes (A : Expression V) : Expression V := .app (.inr .codes) ![A]
abbrev holds (A c : Expression V) : Expression V := .app (.inr .holds) ![A, c]
abbrev collect (A B : Expression V) : Expression V := .app (.inr .collect) ![A, B]
abbrev formationRule : Rule signature where
  parameterCount := 2
  hypotheses := 1
  premise := ![family (.var 0) (.var 1)]
  conclusion := family (.var 0) (codes (.var 1))
abbrev familySchema (out : Judgment (Fin 3)) : Rule signature where
  parameterCount := 3
  hypotheses := 2
  premise := ![family (.var 0) (.var 1), family (extend (.var 0) (.var 1)) (.var 2)]
  conclusion := out
abbrev codeSchema (out : Judgment (Fin 3)) : Rule signature where
  parameterCount := 3
  hypotheses := 2
  premise := ![family (.var 0) (.var 1), term (.var 0) (codes (.var 1)) (.var 2)]
  conclusion := out
abbrev collectRule := familySchema (term (.var 0) (codes (.var 1)) (collect (.var 1) (.var 2)))
abbrev holdsRule := codeSchema (family (extend (.var 0) (.var 1)) (holds (.var 1) (.var 2)))
abbrev propositionRule := codeSchema (proposition (extend (.var 0) (.var 1)) (holds (.var 1) (.var 2)))
abbrev collectBetaRule := familySchema
  (.eq (holds (.var 1) (collect (.var 1) (.var 2))) (trunc (.var 2)))

end SquareKit.Internal.DependentJudgments.PredicateCode
