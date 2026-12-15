import LawClient
import Unrolled
open SuppliedLaw AuthorText SquareKit.Author

example : plan = unrolled := rfl
example : user_lower user_example = unrolled.code := Installed.lowering installed
example (s : Tail) (x y : Word) (z : StackOf s) :
    user_run user_example s x y z = (unrolled.value List.append x y, z) :=
  execution s x y z
