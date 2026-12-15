import SwappedCompare
import Link

open Joint AuthorSource

/-- Even if the other side also uses the edited project the source
    extraction requires its own answer at this non-root key. -/
theorem incompatible :
    live `AuthorText.user_targets ≠
      fill (get swapped) live `AuthorText.user_targets := by
  intro h
  apply SwappedCase.differs
  have old : live `AuthorText.user_targets = get tested `AuthorText.user_targets := rfl
  rw [← old]
  exact (exact_overlap _ _ _).mp h Swapped.AuthorText.user_targets rfl
