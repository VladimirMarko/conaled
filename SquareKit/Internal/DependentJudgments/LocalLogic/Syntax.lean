import SquareKit.Internal.DependentJudgments.IndexedBase.Theory

/-! Guarded local-logic formation, introduction and computation rules. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.LocalLogic
open GuardedTheory PathTransport.Typed
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
inductive Operation where | falseType | falseEliminate | join | left | right | eliminate deriving DecidableEq
abbrev Operation.arity : Operation → Nat | .falseType | .falseEliminate => 1 | .eliminate => 5 | _ => 2
def extraSignature : Signature where
  Operation := Operation
  arity := Operation.arity
  Predicate := Empty
  arguments := Empty.elim
abbrev signature := IndexedBase.signature.sum extraSignature
abbrev Expression (V : Type) := Term signature V
abbrev Judgment (V : Type) := Atom signature V
namespace Syntax
variable {V : Type}
abbrev context (Γ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .context)))))))) ![Γ]
abbrev family (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .family)))))))) ![Γ,A]
abbrev term (Γ A t : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .term)))))))) ![Γ,A,t]
abbrev substitution (Δ Γ σ : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .substitution)))))))) ![Δ,Γ,σ]
abbrev proposition (Γ A : Expression V) : Judgment V := .pred (.inl (.inl (.inl (.inl (.inr .proposition))))) ![Γ,A]
abbrev extend (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .extend)))))))) ![Γ,A]
abbrev weaken (Γ A : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .weaken)))))))) ![Γ,A]
abbrev subTy (A σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTy)))))))) ![A,σ]
abbrev subTm (t σ : Expression V) : Expression V := .app (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTm)))))))) ![t,σ]
abbrev falseType (Γ : Expression V) : Expression V := .app (.inr .falseType) ![Γ]
abbrev falseEliminate (D : Expression V) : Expression V := .app (.inr .falseEliminate) ![D]
abbrev join (A B : Expression V) : Expression V := .app (.inr .join) ![A,B]
abbrev left (A B : Expression V) : Expression V := .app (.inr .left) ![A,B]
abbrev right (A B : Expression V) : Expression V := .app (.inr .right) ![A,B]
abbrev eliminate (A B D a b : Expression V) : Expression V := .app (.inr .eliminate) ![A,B,D,a,b]
end Syntax
abbrev falseSchema (out : Judgment (Fin 1)) : Rule signature where
  parameterCount := 1
  hypotheses := 1
  premise := ![Syntax.context (.var 0)]
  conclusion := out
abbrev falseRule := falseSchema (Syntax.family (.var 0) (Syntax.falseType (.var 0)))
abbrev falsePropositionRule := falseSchema (Syntax.proposition (.var 0) (Syntax.falseType (.var 0)))
abbrev falseEliminationRule : Rule signature where
  parameterCount := 2
  hypotheses := 1
  premise := ![Syntax.proposition (.var 0) (.var 1)]
  conclusion := Syntax.term (Syntax.extend (.var 0) (Syntax.falseType (.var 0)))
    (Syntax.subTy (.var 1) (Syntax.weaken (.var 0) (Syntax.falseType (.var 0)))) (Syntax.falseEliminate (.var 1))
abbrev familySchema (out : Judgment (Fin 3)) : Rule signature where
  parameterCount := 3
  hypotheses := 2
  premise := ![Syntax.family (.var 0) (.var 1),Syntax.family (.var 0) (.var 2)]
  conclusion := out
abbrev joinRule := familySchema (Syntax.family (.var 0) (Syntax.join (.var 1) (.var 2)))
abbrev joinPropositionRule := familySchema (Syntax.proposition (.var 0) (Syntax.join (.var 1) (.var 2)))
abbrev leftRule := familySchema (Syntax.substitution (Syntax.extend (.var 0) (.var 1))
  (Syntax.extend (.var 0) (Syntax.join (.var 1) (.var 2))) (Syntax.left (.var 1) (.var 2)))
abbrev rightRule := familySchema (Syntax.substitution (Syntax.extend (.var 0) (.var 2))
  (Syntax.extend (.var 0) (Syntax.join (.var 1) (.var 2))) (Syntax.right (.var 1) (.var 2)))
abbrev eliminationSchema (out : Judgment (Fin 6)) : Rule signature where
  parameterCount := 6
  hypotheses := 6
  premise := ![Syntax.family (.var 0) (.var 1),Syntax.family (.var 0) (.var 2),Syntax.family (.var 0) (.var 3),
    Syntax.proposition (.var 0) (.var 3),
    Syntax.term (Syntax.extend (.var 0) (.var 1)) (Syntax.subTy (.var 3) (Syntax.weaken (.var 0) (.var 1))) (.var 4),
    Syntax.term (Syntax.extend (.var 0) (.var 2)) (Syntax.subTy (.var 3) (Syntax.weaken (.var 0) (.var 2))) (.var 5)]
  conclusion := out
abbrev eliminationRule := eliminationSchema (Syntax.term (Syntax.extend (.var 0) (Syntax.join (.var 1) (.var 2)))
  (Syntax.subTy (.var 3) (Syntax.weaken (.var 0) (Syntax.join (.var 1) (.var 2))))
  (Syntax.eliminate (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)))
abbrev betaLeftRule := eliminationSchema (.eq (Syntax.subTm (Syntax.eliminate (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
  (Syntax.left (.var 1) (.var 2))) (.var 4))
abbrev betaRightRule := eliminationSchema (.eq (Syntax.subTm (Syntax.eliminate (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
  (Syntax.right (.var 1) (.var 2))) (.var 5))

end SquareKit.Internal.DependentJudgments.LocalLogic
