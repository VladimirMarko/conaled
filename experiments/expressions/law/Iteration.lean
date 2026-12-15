import Repeated
import Recovered
import Expansion

/-! A count is the number of leaves of an authored iteration tree.
This module recovers its recipe without evaluating the direct lowering. -/
namespace IterationCost
open ScopedFamily SquareKit.Author AuthorText

def leaves := foldTree Letter Nat Nat.add (fun _ => 1)

theorem count (t : user_Times) :
    ∀ n, user_iter t Recipe .body (repeated n) = repeated (n + leaves t) := by
  refine branching Letter (fun t => ∀ n,
    user_iter t Recipe .body (repeated n) = repeated (n + leaves t)) ?_ ?_ t
  · intro i n
    rfl
  · intro x y ih jh n
    change user_iter y Recipe .body (user_iter x Recipe .body (repeated n)) =
      repeated (n + (leaves x + leaves y))
    rw [ih, jh, Nat.add_assoc]

theorem quote_count (t : user_Times) :
    quoteHandler (user_handle t) = repeated (leaves t) := by
  have h := count t 0
  rw [Nat.zero_add] at h
  exact h

/-- The concrete count proof identifies the unique recipe even for
a source tree not known at the time this file was written. -/
theorem unique_iteration (t : user_Times) {r : Recipe}
    (law : ∀ (A : Type) f s b, r.eval (A := A) f s b = user_handle t A f s b) :
    r = repeated (leaves t) := by
  have h := (HandlerBounds.characterization (user_handle t)).mp (user_law t)
  exact (h.unique law (SuppliedLaw.derive _ (user_law t))).trans (quote_count t)

end IterationCost
