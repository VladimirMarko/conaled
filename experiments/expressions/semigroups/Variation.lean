import Direct
import Mirror

open AuthorText SquareKit.Author

namespace Identities

def letters (w : FreeSemigroup X) := w.head :: w.tail

theorem glue_letters (p q : FreeSemigroup X) :
    letters (p * q) = letters p ++ letters q := rfl

/-- An independent list observation of the changed interpretation. -/
theorem backwards {X : Type} (p : FreeMagma X) :
    letters (normalize (user_mirror X p)) = (letters (normalize p)).reverse := by
  induction p with
  | ih1 => rfl
  | ih2 a b ha hb =>
    change letters (normalize (user_mirror X b * user_mirror X a)) = _
    rw [map_mul, map_mul, glue_letters, glue_letters, List.reverse_append, ha, hb]

theorem reversed_normal {X : Type} (p : FreeMagma X) :
    letters (user_reverseWord X (normalize p)) = (letters (normalize p)).reverse := by
  change letters (user_reverseWord X (user_normal X p)) = _
  rw [← user_reversed]
  exact backwards p

theorem same_validity {X : Type} (p q : FreeMagma X) :
    user_ValidInAll X (user_mirror X p) (user_mirror X q) ↔ user_ValidInAll X p q :=
  ⟨user_reflectValid X p q, user_mirrorValid X p q⟩

#print axioms reversed_normal
#print axioms same_validity
#eval letters (normalize user_program)
#eval letters (normalize (user_mirror Bool user_program))
#eval user_verdict Bool bitTest (user_mirror Bool user_program) (user_mirror Bool user_target)

end Identities
