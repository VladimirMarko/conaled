import Direct
import Higher

namespace ScopedWords
open AuthorText SquareKit.Author

theorem selected_code : user_code = lower sample := rfl

theorem selected_result (s : Tail) (x y : Word) (z : StackOf s) :
    run sample s x y z = (user_value x y,z) := by
  unfold run
  rw [← selected_code]
  exact user_selected s x y z

end ScopedWords
