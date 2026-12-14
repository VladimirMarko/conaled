import After
import AfterDirect
import Reference

namespace Trial
open AuthorText ScopedWords SquareKit.Author

theorem compiled (s : Tail) (x y : Word) (z : StackOf s) :
    user_run user_example s x y z = (ScopeReference.answer x y, z) ∧
    run sample s x y z = (ScopeReference.answer x y, z) :=
  ⟨user_checked s x y z, checked s x y z⟩

theorem mistake (x y : Word) :
    user_swapped x y = ScopeReference.swapped x y ∧
    swapped x y = ScopeReference.swapped x y := ⟨rfl, rfl⟩

theorem code : user_lower user_example = lower sample := rfl

#print axioms compiled
#print axioms mistake
#print axioms code

#eval user_run user_example singleTail [false] [false] (pushTail [true,true])
#eval run sample singleTail [false] [false] (pushTail [true,true])
#eval user_run user_example singleTail [false] [true] (pushTail [true,true])
#eval run sample singleTail [false] [true] (pushTail [true,true])

end Trial
