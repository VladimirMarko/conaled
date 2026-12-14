import Project
import Choice

namespace Correspondence

/-- The two source patterns have independent interpretations at any
binary operation. The first computes the local once. The second feeds
each first result back into its body. -/
def interpret (v : _root_.AuthorSource.Variant) (f : A → A → A) (x y : A) : A :=
  match v with
  | .once =>
    let t := f x y
    let u := f t x
    f u t
  | .twice =>
    let inner := fun t => f (f y t) (f (f y t) t)
    let first := inner x
    f first (inner first)

def code (v : _root_.AuthorSource.Variant) : _root_.SquareKit.Author.BinaryCode :=
  interpret v
    (_root_.SquareKit.Author.binaryCall _root_.SquareKit.Author.binarySig 0
      _root_.SquareKit.Author.declared)
    (_root_.SquareKit.Author.firstArg _root_.SquareKit.Author.binarySig)
    (_root_.SquareKit.Author.secondArg _root_.SquareKit.Author.binarySig)

variable (s : _root_.SquareKit.Author.Tail) (x y : _root_.SquareKit.Author.Word)
  (z : _root_.SquareKit.Author.StackOf s)

theorem executes_plan (v : _root_.AuthorSource.Variant) :
    _root_.SquareKit.Author.binaryRun _root_.SquareKit.Author.Word
      _root_.SquareKit.Author.appendWord s (code v) x y z =
      (interpret v _root_.List.append x y, z) := by
  rw [_root_.SquareKit.Author.executes]
  cases v <;> rfl

/-- Use the same qualified public names as the validator even if the
translation supplies helpers in this namespace. -/
theorem lowering :
    _root_.AuthorText.user_lower _root_.AuthorText.user_example = code _root_.selected := rfl

theorem execution :
    _root_.AuthorText.user_run _root_.AuthorText.user_example s x y z =
      (interpret _root_.selected _root_.List.append x y, z) := by
  unfold _root_.AuthorText.user_run
  rw [lowering]
  exact executes_plan s x y z _root_.selected

theorem correspondence {base live bytes choice}
    (h : _root_.AuthorSource.check base live bytes = .ok choice)
    (picked : choice.variant = _root_.selected) :
    ∃ es, _root_.AuthorSource.readFile bytes = some es ∧
      _root_.AuthorSource.Corresponds base live [] es ∧ choice.variant.recognizes es = true ∧
      ∀ (s : _root_.SquareKit.Author.Tail) (x y : _root_.SquareKit.Author.Word)
        (z : _root_.SquareKit.Author.StackOf s),
        _root_.AuthorText.user_run _root_.AuthorText.user_example s x y z =
          (interpret choice.variant _root_.List.append x y, z) := by
  obtain ⟨es, src, agree, found⟩ := _root_.AuthorSource.check_sound h
  exact ⟨es, src, agree, found, by rw [picked]; exact execution⟩

#print axioms correspondence
#eval _root_.AuthorText.user_run _root_.AuthorText.user_example
  _root_.SquareKit.Author.singleTail [false] [true] (_root_.SquareKit.Author.pushTail [true,true])

end Correspondence
