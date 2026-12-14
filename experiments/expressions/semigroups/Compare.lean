import Direct
import Trial

open AuthorText SquareKit.Author
namespace Identities

theorem same_normal (X : Type) (p : FreeMagma X) : user_normal X p = normalize p := rfl

theorem same_valid (X : Type) (p q : FreeMagma X) :
    user_ValidInAll X p q ↔ Valid p q := by
  constructor
  · intro h A inst r
    exact h A (· * ·) mul_assoc r
  · intro h A f law r
    let _ : Semigroup A := { mul := f, mul_assoc := law }
    exact h A r

theorem same_decision (X : Type) [DecidableEq X] (p q : FreeMagma X) :
    user_verdict X inferInstance p q = @decide (Valid p q) (solve p q) := by
  unfold user_verdict resultOf
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact same_valid X p q

theorem same_local (X : Type) (seed : FreeMagma X) (body : FreeMagma (Option X)) :
    user_local X seed body = localAt seed body := by
  have eq : user_assignment X seed = fun | none => seed | some x => FreeMagma.of x := by
    funext x
    cases x <;> rfl
  unfold user_local
  rw [eq]
  rfl

theorem same_sample : user_program = sample false := rfl
theorem same_capture : user_captured = sample true := rfl

/-- Inspect the actual dependent answer. For negative cases also provide
the two elements of the separating semigroup. -/
inductive Answer {X : Type} (p q : FreeMagma X) where
  | yes (h : Valid p q)
  | no (a b : FreeSemigroup X) (left : a = normalize p) (right : b = normalize q)
      (apart : a ≠ b)

def answer {X : Type} [DecidableEq X] (p q : FreeMagma X) : Answer p q :=
  match user_solve X inferInstance p q with
  | .isTrue h => .yes ((same_valid X p q).mp h)
  | .isFalse h => .no (user_normal X p) (user_normal X q) rfl rfl (user_freeWitness X p q h)

def display {X : Type} [DecidableEq X] (p q : FreeMagma X) : Option (List X × List X) :=
  match answer p q with
  | .yes _ => none
  | .no a b _ _ _ => some (a.head :: a.tail, b.head :: b.tail)

#print axioms answer
#print axioms user_underTwo
#eval display user_left user_right
#eval display user_left user_swapped
#eval display user_program user_captured

end Identities
