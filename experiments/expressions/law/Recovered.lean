import Project
import Separation
import Source
import Installation
import Selected

open ScopedFamily AuthorText Lean

namespace SuppliedLaw

/-- The author supplies the law in the source vocabulary. Here it must
typecheck for an arbitrary handler, independent of the selected count. -/
theorem derive (h : Handler) (law : user_Natural h) : HandlerBounds.AtEveryEvaluation h :=
  (HandlerBounds.evaluation_iff h).mpr law

theorem recovered : HandlerBounds.AtEveryEvaluation user_active :=
  derive user_active user_activeLaw

/- Check the resolved application itself, since a proof of the same
proposition could have used a different declaration. -/
open AuthorSource in
run_cmd do
  let some info := (← getEnv).find? ``recovered | throwError "missing specialization"
  let some value := info.value? true | throwError "missing proof"
  unless matchesTerm [("derive", ``derive), ("active", ``user_active), ("law", ``user_activeLaw)]
      (.app (.app (.ref "derive") (.ref "active")) (.ref "law")) value do
    throwError "unexpected law application"

def plan : Plan := ⟨chosen, quoteHandler user_active⟩

theorem local_action {A : Type} (f : A → A → A) (a : A) : Installed.LocalAt f a plan.action := by
  intro p
  exact (recovered A f (p user_lhs (user_ignore A a))
    (fun v => p user_rhs (user_newSlot A v))).symm

theorem installed : Installed.Matches plan where
  program := rfl
  code := local_action _ _
  words := local_action _

end SuppliedLaw
