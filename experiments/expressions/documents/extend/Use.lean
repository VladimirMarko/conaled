import Again
import Rebuild

namespace EditExtension
open AuthorText DocumentEdit

theorem code_correspondence (p : Program) : user_wideCode (correspondence p).val = lower (summarize p) := by
  rw [exact_code (correspondence p).property]
  exact congrArg (fun q => lower (summarize q)) (correspondence.left_inv p)

example (p : Program) (d : Document) {s} (z : StackMachine.Stack Word s) :
    StackMachine.WordCode.execute (user_wideCode (correspondence p).val) ((),d) z =
      (direct p d,z) := by
  rw [code_correspondence]
  exact target p d z

end EditExtension
