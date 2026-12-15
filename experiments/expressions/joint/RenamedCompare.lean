import Paths
import RenamedTree
open Joint Frontier
namespace RenamedCase
theorem heads :
    get tested `AuthorText.user_run = get renamed `AuthorText.user_run ∧
    get tested `AuthorText.user_example = get renamed `AuthorText.user_example ∧
    get tested `SquareKit.Author.pushTail = get renamed `SquareKit.Author.pushTail :=
  ⟨rfl,rfl,rfl⟩
theorem differs : get tested `SquareKit.Author.payload ≠ get renamed `SquareKit.Author.payload := by
  change some Slice.SquareKit.Author.payload ≠ some Renamed.SquareKit.Author.payload
  intro eq
  have same := Option.some.inj eq
  let label (c : Lean.ConstantInfo) := match c.type with | .forallE n .. => n | _ => .anonymous
  have impossible : (`w : Lean.Name) = `v := congrArg label same
  revert impossible
  decide +kernel

theorem rejected : ¬ ∀ n, Seen n → Same (get tested) (get renamed) n :=
  refuses supplier differs

end RenamedCase
