import Compare

/-! If a caller can cut arbitrarily many times, observing only the
first character after execution still recovers the whole document. -/
namespace DocumentStudy
open FirstOrderCompiler

def seek : Nat → Script
  | 0 => .var .here
  | n+1 => .prim .cut (seek n)

theorem execute_eq (t : Script) (d : Doc) :
    execute Doc editor t d = eval editor t ((),d) := by
  unfold execute
  rw [StackMachine.interpreted_agrees,Interpretation.translate_ident,StackMachine.compile_correct]

theorem probe (d : Doc) (n : Nat) :
    (execute Doc editor (seek n) d).head? = d[n]? := by
  have moves (m : Nat) : eval editor (seek m) ((),d) = d.drop m := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [seek,eval,editor,ih,List.drop_drop]
  rw [execute_eq,moves,List.head?_drop]

theorem observes_iff (b : Buffer) (d : Doc) :
    (∀ t : Script, (showDoc (execute Buffer buffer t b)).head? =
      (execute Doc editor t d).head?) ↔ showDoc b = d := by
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    rw [← probe,← probe]
    exact (congrArg List.head? (visible (seek i) b)).symm.trans (h (seek i))
  · rintro rfl t
    rw [visible]

example : showDoc ([true],[false]) = [true,false] := rfl
example : ¬∀ t : Script, (showDoc (execute Buffer buffer t ([true],[false]))).head? =
    (execute Doc editor t [true]).head? := by
  rw [observes_iff]
  decide

example (x y : Bool) (xs : Doc) :
    run (exampleEdit false) (x :: y :: xs) = run (exampleEdit true) (x :: y :: xs) ↔ x = y := by
  rw [agreement]
  simp

example (x : Bool) : run (exampleEdit false) [x] ≠ run (exampleEdit true) [x] := by
  rw [Ne,agreement]
  simp

end DocumentStudy
