import World
import Examples.UnaryReadings

namespace OpenFold
open SquareKit.Author SquareKit.DependentTheoryMaps

/-- A checked pair of actions for one fixed comparison. -/
structure Checked {T : Target} {A : Type} (C : Comparison T A) (S : Binding) where
  direct : ActionOn S A
  code : Action T S
  local_law : ∀ s, Local C direct code s

namespace Checked

variable {T : Target} {A V : Type} {C : Comparison T A} {S U : Binding}

def join (S U : Binding) : Binding where
  Symbol := S.Symbol ⊕ U.Symbol
  arity := Sum.elim S.arity U.arity
  binds
    | .inl s => S.binds s
    | .inr u => U.binds u

def inclusion (S U : Binding) : OperationMap S (join S U) where
  operation s xs := .app (.inl s) xs
  natural := by intros; rfl

def extend (p : Checked C S) (q : Checked C U) : Checked C (join S U) where
  direct
    | .inl s => p.direct s
    | .inr u => q.direct u
  code
    | g, .inl s => p.code g s
    | g, .inr u => q.code g u
  local_law
    | .inl s => p.local_law s
    | .inr u => q.local_law u

variable (p : Checked C S) (q : Checked C U)

theorem meaning (ρ : V → A) (t : Raw S V) :
    meaningOf (join S U) A (p.extend q).direct V ρ ((inclusion S U).act t) =
      meaningOf S A p.direct V ρ t :=
  UnaryBody.meaning_map (inclusion S U) p.direct (p.extend q).direct
    (by intros; rfl) V ρ t

theorem compile {g : T.Scope} (ρ : V → T.Slot g) (t : Raw S V) :
    lower T (p.extend q).code ρ ((inclusion S U).act t) = lower T p.code ρ t := by
  induction t generalizing g with
  | var => rfl
  | app s xs ih =>
    rw [OperationMap.act]
    simp only [inclusion, lower]
    apply congrArg (p.code g s)
    funext i d r ys
    exact ih i (Sum.elim ys (fun x => T.move r (ρ x)))

end Checked
end OpenFold
