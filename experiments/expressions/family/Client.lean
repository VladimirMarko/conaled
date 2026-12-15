import Installation
import Selected

namespace Installed

theorem installed : Matches _root_.selected where
  program := rfl
  code := by intro p; rfl
  words := by intro x p; rfl

theorem correspondence {base live bytes plan}
    (h : _root_.ScopedFamily.check base live bytes = .ok plan) (picked : plan = _root_.selected) :
    ∃ es, _root_.AuthorSource.readFile bytes = some es ∧ _root_.AuthorSource.Corresponds base live
      [] es ∧
      _root_.ScopedFamily.select es = .ok plan ∧ _root_.AuthorText.user_example = encode
        plan.program ∧
      _root_.AuthorText.user_lower _root_.AuthorText.user_example = plan.code ∧
      ∀ (s : _root_.SquareKit.Author.Tail) (x y : _root_.SquareKit.Author.Word)
        (z : _root_.SquareKit.Author.StackOf s),
        _root_.AuthorText.user_direct _root_.AuthorText.user_example x y = plan.value
          _root_.List.append x y ∧
        _root_.AuthorText.user_run _root_.AuthorText.user_example s x y z = (plan.value
          _root_.List.append x y, z) := by
  obtain ⟨es, src, agree, found⟩ := _root_.ScopedFamily.check_sound h
  subst plan
  exact ⟨es, src, agree, found, installed.program, lowering installed,
    fun i u v w => ⟨direct installed u v, execution installed i u v w⟩⟩

#print axioms correspondence
#eval _root_.AuthorText.user_run _root_.AuthorText.user_example _root_.SquareKit.Author.singleTail
  [false] [true] (_root_.SquareKit.Author.pushTail [true,true])
end Installed
