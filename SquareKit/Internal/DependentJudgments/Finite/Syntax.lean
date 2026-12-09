import SquareKit.Internal.DependentJudgments.LocalLogic.Theory

/-! Source rules for finite numerals, boundary cases and equality of inhabitants. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
inductive Operation where | numeral (n : Nat) | zeroFalse | onePoint | decide deriving DecidableEq
abbrev Operation.arity : Operation → Nat | .decide => 3 | _ => 1
def extraSignature : Signature where
  Operation := Operation
  arity := Operation.arity
  Predicate := Empty
  arguments := Empty.elim
abbrev signature := LocalLogic.signature.sum extraSignature
abbrev Expression (V : Type) := Term signature V
abbrev Judgment (V : Type) := Atom signature V
namespace Syntax
variable {V : Type}
abbrev context (Γ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .context))))))))) ![Γ]
abbrev family (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .family))))))))) ![Γ,A]
abbrev term (Γ A t : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .term))))))))) ![Γ,A,t]
abbrev proposition (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inr .proposition)))))) ![Γ,A]
abbrev base (Γ : Expression V) : Expression V := .app (.inl (.inl (.inr .base))) ![Γ]
abbrev fiber (n : Expression V) : Expression V := .app (.inl (.inl (.inr .fiber))) ![n]
abbrev extend (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .extend))))))))) ![Γ,A]
abbrev weaken (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .weaken))))))))) ![Γ,A]
abbrev subTy (A σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTy))))))))) ![A,σ]
abbrev identity (A x y : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr .identity))))))))) ![A,x,y]
abbrev pi (A B : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inr .pi))))))) ![A,B]
abbrev join (A B : Expression V) : Expression V := .app (.inl (.inr .join)) ![A,B]
abbrev falseType (Γ : Expression V) : Expression V := .app (.inl (.inr .falseType)) ![Γ]
abbrev numeral (Γ : Expression V) (n : Nat) : Expression V := .app (.inr (.numeral n)) ![Γ]
abbrev zeroFalse (Γ : Expression V) : Expression V := .app (.inr .zeroFalse) ![Γ]
abbrev onePoint (Γ : Expression V) : Expression V := .app (.inr .onePoint) ![Γ]
abbrev decide (n x y : Expression V) : Expression V := .app (.inr .decide) ![n,x,y]
abbrev decisionType (Γ A x y : Expression V) := join (identity A x y)
  (pi (identity A x y) (subTy (falseType Γ) (weaken Γ (identity A x y))))
end Syntax
abbrev contextSchema (out : Judgment (Fin 1)) : Rule signature where
  parameterCount := 1
  hypotheses := 1
  premise := ![Syntax.context (.var 0)]
  conclusion := out
abbrev numeralRule (n : Nat) := contextSchema (Syntax.term (.var 0) (Syntax.base (.var 0)) (Syntax.numeral (.var 0) n))
abbrev zeroRule := contextSchema (Syntax.term (Syntax.extend (.var 0) (Syntax.fiber (Syntax.numeral (.var 0) 0)))
  (Syntax.subTy (Syntax.falseType (.var 0)) (Syntax.weaken (.var 0) (Syntax.fiber (Syntax.numeral (.var 0) 0))))
  (Syntax.zeroFalse (.var 0)))
abbrev oneRule := contextSchema (Syntax.term (.var 0) (Syntax.fiber (Syntax.numeral (.var 0) 1)) (Syntax.onePoint (.var 0)))
abbrev onePropositionRule := contextSchema (Syntax.proposition (.var 0) (Syntax.fiber (Syntax.numeral (.var 0) 1)))
abbrev decisionSchema (out : Judgment (Fin 4)) : Rule signature where
  parameterCount := 4
  hypotheses := 3
  premise := ![Syntax.term (.var 0) (Syntax.base (.var 0)) (.var 1),
    Syntax.term (.var 0) (Syntax.fiber (.var 1)) (.var 2),Syntax.term (.var 0) (Syntax.fiber (.var 1)) (.var 3)]
  conclusion := out
abbrev decisionRule := decisionSchema (Syntax.term (.var 0)
  (Syntax.decisionType (.var 0) (Syntax.fiber (.var 1)) (.var 2) (.var 3))
  (Syntax.decide (.var 1) (.var 2) (.var 3)))
abbrev identityPropositionRule := decisionSchema (Syntax.proposition (.var 0)
  (Syntax.identity (Syntax.fiber (.var 1)) (.var 2) (.var 3)))

end SquareKit.Internal.DependentJudgments.Finite
