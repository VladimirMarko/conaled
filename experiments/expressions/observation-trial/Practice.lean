import Submitted
namespace ChangeTrial
open AuthorText SquareKit.Author

theorem red_rule (w : Word) : user_privateUpdate w = w ++ [true] := by rfl
theorem blue_rule (w : Word) : user_publicUpdate w = w ++ [false] := by rfl

end ChangeTrial
