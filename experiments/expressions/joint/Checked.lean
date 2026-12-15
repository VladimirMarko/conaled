import Link
import Boundary

open Joint AuthorSource Frontier SquareKit.Author

theorem certified (w : Word) :
    check refTable newTable current.toUTF8 = .ok ⟨.once, 53⟩ ∧
    (∀ n, Reach refTable roots boundary n → Same refTable newTable n) ∧
    AuthorText.user_run AuthorText.user_example singleTail [false] [true] (pushTail w) =
      ([false,true,false,false,true],w,()) := by
  refine ⟨jointly.1,jointly.2,?_⟩
  obtain ⟨_,_,_,_,eq⟩ := closed
  exact eq singleTail [false] [true] (pushTail w)

theorem approved : Slice.ends = boundary ∧ Other.ends = boundary := ⟨rfl, rfl⟩
#print axioms certified
