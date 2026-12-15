import Paths
import SwappedTree
open Joint Frontier
namespace SwappedCase
theorem heads :
    get tested `AuthorText.user_run = get swapped `AuthorText.user_run ∧
    get tested `AuthorText.user_example = get swapped `AuthorText.user_example ∧
    get tested `SquareKit.Author.pushTail = get swapped `SquareKit.Author.pushTail :=
  ⟨rfl,rfl,rfl⟩
theorem differs : get tested `AuthorText.user_targets ≠ get swapped `AuthorText.user_targets := by
  change some Slice.AuthorText.user_targets ≠ some Swapped.AuthorText.user_targets
  intro eq
  have same := Option.some.inj eq
  let last (c : Lean.ConstantInfo) :=
    match c.value? with
    | some (.lam _ _ (.app _ (.const n _)) _) => n
    | _ => .anonymous
  have diff : (`AuthorText.user_Y : Lean.Name) = `AuthorText.user_X := congrArg last same
  revert diff
  decide +kernel

theorem rejected : ¬ ∀ n, Seen n → Same (get tested) (get swapped) n :=
  refuses target differs

end SwappedCase
