import Receipt

/-! A second consumer can check its own input against the stored text
and specialize the closed result without running the source validator. -/

open scoped SquareKit.FiniteTheory.Script

def requested := include_str "input.forms"
theorem same_request : requested = Live.text := by literal_text

theorem reused : AuthorSource.check base live requested.toUTF8 = .ok ⟨.once, 53⟩ := by
  rw [same_request, ← same_text]
  exact success

open SquareKit.Author in
theorem answer (s : Tail) (x y : Word) (z : StackOf s) :
    _root_.AuthorText.user_run _root_.AuthorText.user_example s x y z =
      (((x ++ y) ++ x) ++ (x ++ y), z) := by
  obtain ⟨_, _, _, _, run⟩ := closed
  exact run s x y z
