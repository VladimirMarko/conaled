import Recover

namespace EditComparison
open AuthorText DocumentEdit

def convert (r : user_Row) : Row := (field r.1,r.2)

theorem convert_lookup (r : user_Row) (d : Document) :
    lookup d (convert r) = user_lookup d r := by
  obtain ⟨i,w⟩ := r
  cases i <;> rfl

theorem rows {p : user_Edit} (h : user_Generated p) :
    both convert (user_plan p) = plan (recover p) := by
  apply (sample_iff _ _).mp
  have eq : decode (both convert (user_plan p)) marker =
      user_decode (user_plan p) marker :=
    Prod.ext (convert_lookup _ marker) (convert_lookup _ marker)
  exact eq.trans ((user_correct p h marker).trans ((congrFun (faithful h) marker).trans
    (correct _ marker).symm))

theorem convert_project (r : user_Row) : user_project r = project (convert r) := by
  obtain ⟨i,w⟩ := r
  cases i <;> rfl

theorem term {p : user_Edit} (h : user_Generated p) :
    user_term p = lower (plan (recover p)) := by
  rw [← rows h]
  exact congrArg₂ FirstOrderCompiler.Term.pair
    (convert_project (user_plan p).1) (convert_project (user_plan p).2)

theorem compiled {p : user_Edit} (h : user_Generated p) (d : Document) {s}
    (z : StackMachine.Stack Word s) :
    user_machine p s d z = execute (plan (recover p)) d z := by
  unfold user_machine
  rw [term h]
  rfl

theorem agreement {p : user_Edit} (h : user_Generated p) (d : Document) {s}
    (z : StackMachine.Stack Word s) :
    user_machine p s d z = (run (recover p) d,z) :=
  (compiled h d z).trans (end_to_end _ d z)

end EditComparison
