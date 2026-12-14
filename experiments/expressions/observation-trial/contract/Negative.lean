import Reference

namespace ChangeTrial
open SquareKit.Author AuthorText

example :
    ([false, true, true] : Word).filter id = ([true, false, true] : Word).filter id ∧
    project (user_push blue) (user_push red) [false, true, true] ≠
      project (user_push blue) (user_push red) [true, false, true] ∧
    user_push blue [] ≠ expectedPrivate [] ∧ user_push red [] ≠ expectedPublic [] := by
  decide +kernel

end ChangeTrial
