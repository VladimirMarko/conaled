import Alignment
import Combined

namespace OpenFold
open SquareKit.Author SquareKit.DependentTheoryMaps

variable {S U : Binding} {T : Target} {A V W : Type} {C : Comparison T A}
  (p : Alignment S U) (b : Checked C U)

def restrict : Checked C S where
  direct s a := b.direct (p.symbol s) fun i x => a (p.child s i) (x ∘ p.slot s i)
  code g s a := b.code g (p.symbol s) fun i d r y =>
    a (p.child s i) d r (y ∘ p.slot s i)
  local_law := by
    intro s g env x y h
    apply b.local_law
    intro i d r τ e u v l
    exact h (p.child s i) d r τ e _ _ fun j => l (p.slot s i j)

theorem lower_rename (a : Action T S) (f : V → W) {g : T.Scope}
    (ρ : W → T.Slot g) (t : Raw S V) :
    lower T a ρ (Expr.rename f t) = lower T a (ρ ∘ f) t := by
  induction t generalizing W g with
  | var => rfl
  | app s xs ih =>
    rw [Expr.rename,lower,lower]
    apply congrArg (a g s)
    funext i d r ys
    rw [ih]
    apply congrArg (fun z => lower T a z (xs i))
    funext x
    cases x <;> rfl

theorem restrict_code {g : T.Scope} (ρ : V → T.Slot g) (t : Raw S V) :
    lower T b.code ρ (p.operations.act t) = lower T (restrict p b).code ρ t := by
  induction t generalizing g with
  | var => rfl
  | app s xs ih =>
    rw [OperationMap.act]
    simp only [Alignment.operations,lower,restrict]
    apply congrArg (b.code g (p.symbol s))
    funext i d r ys
    rw [lower_rename]
    refine Eq.trans ?_ (ih (p.child s i) _)
    apply congrArg (fun z => lower T b.code z _)
    funext x
    cases x <;> rfl

theorem meaning_rename (a : ActionOn S A) (f : V → W)
    (ρ : W → A) (t : Raw S V) :
    meaningOf S A a W ρ (Expr.rename f t) = meaningOf S A a V (ρ ∘ f) t := by
  rw [← Expr.subst_vars]
  exact substitution S A a V W ρ (fun x => .var (f x)) t

theorem restrict_meaning (ρ : V → A) (t : Raw S V) :
    meaningOf U A b.direct V ρ (p.operations.act t) =
      meaningOf S A (restrict p b).direct V ρ t := by
  apply UnaryBody.meaning_map
  intro W env s xs
  unfold meaningOf
  rw [Alignment.operations,SquareKit.DependentPairJudgments.Contextual.Algebra.eval]
  apply congrArg (b.direct (p.symbol s))
  funext i ys
  refine (meaning_rename b.direct (Sum.map (p.slot s i) id) (Sum.elim ys env)
    (xs (p.child s i))).trans ?_
  apply congrArg (fun z => meaningOf U A b.direct _ z (xs (p.child s i)))
  funext x
  cases x <;> rfl

end OpenFold
