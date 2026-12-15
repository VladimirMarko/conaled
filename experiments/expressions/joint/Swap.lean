import Evidence
import Validation
import Selection
import Visible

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

open SquareKit.Author
theorem result (x y : Word) (k : Tail) (z : StackOf k) :
    AuthorText.user_run AuthorText.user_example k x y z =
      (((y ++ x) ++ y) ++ (y ++ x),z) :=
  AuthorText.user_checked k x y z

theorem changed_answer (w : Word) :
    AuthorText.user_run AuthorText.user_example singleTail [false] [true] (pushTail w) ≠
    ([false,true,false,false,true],w,()) := by
  rw [result]
  intro h
  have eq := congrArg Prod.fst h
  change [true,false,true,true,false] = [false,true,false,false,true] at eq
  cases eq
#print axioms result
#print axioms changed_answer
