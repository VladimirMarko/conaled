import Lean
import Examples.ScriptReplay

/-! Check a closed string equality by reflexivity. The diagnostic uses kernel conversion.
The stored proof is ordinary Eq.refl and undergoes declaration checking as usual. -/

namespace SquareKit.FiniteTheory.Script

open Lean Elab Tactic in
scoped elab "literal_text" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let some (ty, lhs, rhs) := target.eq? | throwError "expected equality of strings"
  unless ty.isConstOf ``String && !target.hasMVar && !target.hasFVar do
    throwError "expected a closed equality of strings"
  unless Kernel.isDefEqGuarded (← getEnv) {} lhs rhs do
    throwError "string literal does not match"
  (← getMainGoal).assign (← Meta.mkEqRefl lhs)

end SquareKit.FiniteTheory.Script
