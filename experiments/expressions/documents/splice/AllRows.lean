import Equivalent

namespace SpliceTrial
open DocumentEdit Field AuthorText EditComparison

/-- Append a fixed word to both fields. -/
def extend : Word → Edit
  | [] => .skip
  | b :: w => .seq (.seq (.add heading b) (.add body b)) (extend w)

theorem run_extend (w : Word) (d : Document) :
    run (extend w) d = (d.1 ++ w,d.2 ++ w) := by
  induction w generalizing d with
  | nil => simp [extend,run,act]
  | cons b w ih =>
    change run (extend w) (d.1 ++ [b],d.2 ++ [b]) = _
    rw [ih]
    simp

def line (r : Row) := Edit.seq (.copy r.1) (extend r.2)

theorem line_result (r : Row) (d : Document) :
    run (line r) d = (lookup d r,lookup d r) :=
  run_extend _ (copy r.1 d)

def assemble (p : Plan) : Edit := .splice (line p.1) (line p.2)

theorem full (p : Plan) : plan (assemble p) = p := by
  apply (sample_iff _ _).mp
  rw [correct,assemble,spliceRule,line_result,line_result]
  rfl

theorem all_generated (p : Plan) :
    ∃ e : user_Edit, user_Generated e ∧ both convert (user_plan e) = p :=
  ⟨_,generated (assemble p),by rw [rows (generated _),recover_encode,full]⟩

example : plan (.splice (.copy body) (.copy heading)) = ((body,[]),(heading,[])) := rfl

end SpliceTrial
