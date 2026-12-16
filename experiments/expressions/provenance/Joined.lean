import Replay
import Run
import Selected

open Lean Explanation

theorem same_owner : ownerFirst = actual := rfl
theorem same_helper : helperFirst = auxInfo := rfl
theorem intended_owner : root = `AuthorText.user_certified := rfl
theorem intended_helper : auxName = `AuthorText.user_certified._proof_1 := rfl

run_cmd do
  let some target ← IO.getEnv "APPROVED_MODULE" | throwError "missing module path"
  unless (← IO.FS.realPath (← findOLean `Project)) == (← IO.FS.realPath target) do
    throwError "shadowed Project"
  let env ← getEnv
  for n in [`AuthorText.user_certified,`AuthorText.user_certified._proof_1] do
    let some i := env.getModuleIdxFor? n | throwError "missing module"
    unless env.header.moduleNames[i.toNat]! == `Project do throwError "wrong module"
    logInfo m!"{n} line {(← findDeclarationRangesCore? n).map (·.range.pos.line)}"

namespace Explanation

noncomputable def observed {A : Type} (c : Context A) : Observation A :=
  ⟨c,ownerFirst.index,helperFirst.index,helperFirst.cached⟩

end Explanation
