import Proof
open Joint Frontier

def roots := [`AuthorText.user_run,`AuthorText.user_example,`SquareKit.Author.pushTail]
theorem reachable : ∀ n, Reach (get tested) roots Slice.ends n →
    Same (get tested) (get tested) n := by
  apply covers _ accepted_table rfl
  exact List.all_eq_true.mp (show roots.all (fun n => (get tested n).isSome) = true by decide +kernel)

#print axioms reachable
