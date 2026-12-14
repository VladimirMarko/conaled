import Reference
import Submitted

namespace ChangeTrial
open SquareKit.Author AuthorText Histories

theorem private_all : user_privateUpdate = expectedPrivate := by
  funext w
  rfl

theorem public_all : user_publicUpdate = expectedPublic := by
  funext w
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (List.cons b) ih

theorem exact_change (p : Experiment) (g : Generated p) :
    p user_privateUpdate user_publicUpdate collect [] [] =
      (raw p).map (fun x => (project expectedPrivate expectedPublic x.1,x.2)) := by
  rw [certified p g, private_all, public_all]


/-- The actual submitted pair cannot detect an omitted deletion. -/
theorem missed_deletion :
    project (user_push red) expectedPublic user_firstWord =
      project expectedPrivate expectedPublic user_firstWord ∧
    project (user_push red) expectedPublic user_secondWord =
      project expectedPrivate expectedPublic user_secondWord ∧
    user_push red [blue] ≠ expectedPrivate [blue] := by
  decide +kernel

/-- The extra witness exercises deletion on a nonempty word. -/
theorem nonempty :
    project user_privateUpdate user_publicUpdate [blue,red,blue] = [blue,red,red,blue] ∧
    project user_privateUpdate user_publicUpdate [blue,blue] = [red,blue,red,blue] := by
  decide +kernel

end ChangeTrial
