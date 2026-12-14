import Direct
import Examples.FactorLibrary

namespace Cut
open FactorModel
open FreeMagma Identities

def word (p : FreeMagma X) := spell (normalize p)

theorem word_fork (p q : FreeMagma X) : word (p * q) = word p ++ word q := by
  unfold word
  rw [map_mul]
  rfl

def input [DecidableEq X] (s : Window X) (x : X) := project s [x]

theorem evaluate [DecidableEq X] (s : Window X) (p : FreeMagma X) :
    lift (input s) p = project s (word p) := by
  induction p using FreeMagma.recOnMul with
  | ih1 x => rfl
  | ih2 p q hp hq => rw [map_mul, hp, hq, word_fork, product]

/-- The selected window need only keep the first word. -/
theorem detects_at [DecidableEq X] (p q : FreeMagma X) (w : Window X) (h : word p ∈ w.words) :
    lift (input w) p = lift (input w) q ↔ Valid p q := by
  rw [evaluate, evaluate, criterion]
  exact ⟨fun e => spell_injective (FactorModel.reflect w h e),
    fun e => congrArg (project w ∘ spell) e⟩

theorem detects [DecidableEq X] (p q : FreeMagma X) :
    lift (input (window (word p))) p = lift (input (window (word p))) q ↔ Valid p q :=
  detects_at p q _ ((mem_factors _ _).mpr (List.infix_refl _))

/-- A negative certificate supplies an arbitrary word as a model description.
The checker folds both trees directly in that finite algebra. -/
def rejects [DecidableEq X] (p q : FreeMagma X) (s : List X) : Bool :=
  decide (lift (input (window s)) p ≠ lift (input (window s)) q)

theorem rejection [DecidableEq X] (p q : FreeMagma X) :
    (∃ s, rejects p q s = true) ↔ ¬ Valid p q := by
  constructor
  · rintro ⟨s, h⟩ valid
    exact of_decide_eq_true h (valid _ (input (window s)))
  · intro h
    exact ⟨word p, decide_eq_true (mt (detects p q).mp h)⟩

def FiniteAgreement (p q : FreeMagma X) : Prop :=
  ∀ (A : Type) [Semigroup A] [DecidableEq A] (enum : List A),
    (∀ a, a ∈ enum) → ∀ u : X → A, lift u p = lift u q

theorem finite_iff [DecidableEq X] (p q : FreeMagma X) : FiniteAgreement p q ↔ Valid p q := by
  refine ⟨fun h => (detects p q).mp ?_, fun h A _ _ _ _ => h A⟩
  exact h _ (states _) (cover _) (input _)

#print axioms finite_iff
end Cut
