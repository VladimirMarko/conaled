import Applications.Stack.Interpretation
import SquareKit.FirstOrderComparison

/-! Two interpretations of a common source can use different target
vocabularies. Compare them by pulling the operation meanings back. -/
namespace StackMachine
open FirstOrderCompiler FirstOrderRelations

variable {P Q U : Ty → Ty → Type}
    (R : Relational.RelRep)
    (i : Interpretation P Q) (j : Interpretation P U)
    (f : {a b : Ty} → Q a b → Val R.R a → Val R.R b)
    (g : {a b : Ty} → U a b → Val R.S a → Val R.S b)

/-- Compare two interpretations of any open source, allowing independent
target vocabularies, representations and stack tails. -/
def Across : Prop :=
  ∀ {Γ a} (t : Term P Γ a) {x y}, Related R (context Γ) x y →
    ∀ {s u} (z : Stack R.R s) (w : Stack R.S u),
      let l := run f ((interpreted i f t).code s) (x,z)
      let r := run g ((interpreted j g t).code u) (y,w)
      Related R a l.1 r.1 ∧ l.2 = z ∧ r.2 = w

/-- Testing a primitive at the variable in its own argument context
recovers the local law. Even a constant has such a context. -/
theorem across_iff :
    Across R i j f g ↔ Compatible R (Interpretation.pull i f) (Interpretation.pull j g) := by
  constructor
  · intro h a b p x y e
    have k := h (Γ := [a]) (.prim p (.var .here))
      (x := ((),x)) (y := ((),y)) ⟨trivial,e⟩ (s := []) (u := []) () ()
    dsimp only at k
    rw [interpreted_correct i f, interpreted_correct j g] at k
    exact k.1
  · intro h Γ a t x y e s u z w
    dsimp only
    rw [interpreted_correct i f, interpreted_correct j g]
    exact ⟨eval_related _ _ _ h t e,rfl,rfl⟩

end StackMachine
