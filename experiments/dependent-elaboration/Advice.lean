import Mathlib.Tactic.CategoryTheory.BicategoryCoherence
set_option autoImplicit false
set_option warningAsError true
open CategoryTheory Bicategory

-- The residual goals are rendered before restoration, while their local
-- contexts still exist. Only the diagnostic string leaves the preview.
open Lean Elab Tactic

-- Limit the experiment to a single forward local equality. A change in
-- the pinned checker's explanation should cause this heuristic to decline.
private def preview (e : Ident) : TacticM String := withMainContext do
  let witness ← getFVarId e
  let some (_, lhs, _) := (← witness.getType).eq? | throwError "expected equality"
  unless lhs.isFVar && (← getMainTarget).containsFVar witness do
    throwError "expected a variable and a visible witness"
  let original ← saveState
  let reason ← try
      withoutRecover <| evalTactic (← `(tactic| rw [($e)]))
      pure ""
    catch ex =>
      if ex.isMaxHeartbeat then throw ex
      ex.toMessageData.toString
    finally
      original.restore true
  unless reason.contains "motive is not type correct" &&
      reason.contains s!"The argument\n  {e.getId}\nhas type" do
    throwError "no stale equality identified"
  withoutRecover <| evalTactic (← `(tactic| subst $e))
  let goals ← (← getUnsolvedGoals).mapM fun g => do
    return (← Meta.ppGoal g).pretty
  let edit := s!"Try: subst {e.getId}\nRemaining goals ({goals.length})"
  let cause := s!"Abstracting {← Meta.ppExpr lhs} leaves {e.getId} indexed by its old value."
  return String.intercalate "\n" ([reason, cause, edit] ++ goals)

private def advise (e : Ident) (limit : Nat) : TacticM Unit := do
  let initial ← saveState
  let start ← IO.getNumHeartbeats
  let budget := min limit (← getRemainingHeartbeats)
  if budget == 0 then throwError "no preview budget"
  let result ← try
      withTheReader Core.Context (fun ctx =>
        { ctx with initHeartbeats := start, maxHeartbeats := budget }) do
          let msg ← preview e
          checkSystem "preview"
          pure msg
    finally
      initial.restore true
  logInfo result

local elab "advise_subst " e:ident : tactic => advise e 10000000

variable {B : Type} [Bicategory B]
set_option linter.unusedTactic false in
theorem advisedUnit {b : B} {u : b ⟶ b} (e : u = 𝟙 b) :
    (λ_ u).symm ≪≫ whiskerRightIso (eqToIso e).symm u =
      (ρ_ u).symm ≪≫ whiskerLeftIso u (eqToIso e).symm := by
  advise_subst e
  subst e
  apply Iso.ext
  dsimp [whiskerRightIso, whiskerLeftIso]
  simp only [id_whiskerRight, whiskerLeft_id, Category.comp_id]
  exact congrArg Iso.inv (Iso.ext unitors_equal)

-- This caller still has an independent second goal during the preview.
set_option linter.unusedTactic false in
theorem advisedFin {m n k : Nat} (e : m = n) (i : Fin m) (h : i.val = k) :
    (Fin.cast e i).val = k ∧ m = n := by
  constructor
  advise_subst e
  subst e
  exact h
  exact e

example (m n : Nat) (e : m = n) : m + 1 = n + 1 := by
  fail_if_success advise_subst e
  rw [e]

example (m n : Nat) (e : m + 1 = n + 1) :
    (Fin.cast e ⟨m, Nat.lt_succ_self m⟩).val = m := by
  fail_if_success advise_subst e
  rfl

example (m n : Nat) (_e : m = n) : True := by
  fail_if_success advise_subst _e
  trivial

example (n : Nat) (h : n = 0) : n = 0 := by
  fail_if_success advise_subst n
  exact h

-- The first broken argument is i, although e occurs later.
example (m n : Nat) (e : m = n) (i : Fin m) :
    i = i ∧ Fin.cast e i = Fin.cast e i := by
  fail_if_success rw [e]
  fail_if_success advise_subst e
  exact ⟨rfl, rfl⟩

-- Catch inside the test so fail_if_success cannot mask a leaked assignment.
local elab "timeout_preview " e:ident : tactic => do
  let goals ← getGoals
  let timedOut ← tryCatchRuntimeEx (do
    advise e 1
    pure false) fun ex => do
      unless ex.isMaxHeartbeat do throw ex
      pure true
  unless timedOut && goals == (← getGoals) && !(← (← getMainGoal).isAssigned) do
    throwError "expected timeout with original goals"

set_option linter.unusedTactic false in
example {m n : Nat} (e : m = n) (i : Fin m) : (Fin.cast e i).val = i.val := by
  timeout_preview e
  subst e
  rfl

set_option linter.unusedTactic false in
theorem advisedVector {m n : Nat} (e : m = n) (v : Vector Nat m) :
    (v.cast e).toArray = v.toArray := by
  advise_subst e
  subst e
  rfl

#print axioms advisedUnit
#print axioms advisedFin
#print axioms advisedVector
