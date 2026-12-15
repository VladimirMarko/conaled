import Paths
import ChangedTree
open Joint Frontier
namespace ChangedCase
theorem heads :
    get tested `AuthorText.user_run = get changed `AuthorText.user_run ∧
    get tested `AuthorText.user_example = get changed `AuthorText.user_example ∧
    get tested `SquareKit.Author.pushTail = get changed `SquareKit.Author.pushTail :=
  ⟨rfl,rfl,rfl⟩
theorem differs : get tested `SquareKit.Author.payload ≠ get changed `SquareKit.Author.payload := by
  change some Slice.SquareKit.Author.payload ≠ some Changed.SquareKit.Author.payload
  intro eq
  have same := Option.some.inj eq
  cases same

theorem rejected : ¬ ∀ n, Seen n → Same (get tested) (get changed) n :=
  refuses supplier differs

end ChangedCase
