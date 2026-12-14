import Evidence
import Validation
import Selection
import Visible
import Client

open AuthorSource

theorem accept_once {b l : Snapshot} {bytes es} (src : readFile bytes = some es)
    (valid : firstError b l [] es = none) (matched : Variant.once.recognizes es = true)
    (size : (es.countP fun | .declare .. => true | _ => false) = 53) :
    check b l bytes = .ok ⟨.once, 53⟩ := by
  unfold check
  rw [src]
  simp only [valid, matched, ↓reduceIte]
  exact congrArg (fun n => (Except.ok (ε := String) (Selection.mk .once n))) size

theorem success : check base live current.toUTF8 = .ok ⟨.once, 53⟩ :=
  accept_once reading accepted branch (by decide +kernel)

theorem transported {b l : Snapshot}
    (h : ∀ e ∈ Live.entries, Visible base live b l e) :
    check b l current.toUTF8 = .ok ⟨.once, 53⟩ :=
  (check_visible reading h).symm.trans success

/-- Tie the checked branch to the actual tag and named execution. -/
theorem closed :
    ∃ es, readFile current.toUTF8 = some es ∧ Corresponds base live [] es ∧
      _root_.selected.recognizes es = true ∧
      ∀ (s : SquareKit.Author.Tail) (x y : SquareKit.Author.Word)
        (z : SquareKit.Author.StackOf s),
        _root_.AuthorText.user_run _root_.AuthorText.user_example s x y z =
          (_root_.Correspondence.interpret _root_.selected List.append x y, z) :=
  _root_.Correspondence.correspondence (choice := ⟨.once, 53⟩) success rfl
#print axioms closed

example : check base live current.toUTF8 ≠ .ok ⟨.twice, 53⟩ := by
  rw [success]
  intro h
  cases h
