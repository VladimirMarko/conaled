import Appearance
open Lean Elab Explanation
run_cmd do
  let owner := `AuthorText.user_certified
  let helper := owner ++ `_proof_1
  let (a,b) ← observe (← getEnv) "Project.lean" owner helper
  for (n,obs) in [(`ownerFirst,a),(`helperFirst,b)] do
    install n (mkConst ``ConstantInfo) (← ofExcept (recordExpr obs.record))
    install (n ++ `index) (mkConst ``Nat) (toExpr obs.command)
    install (n ++ `cached) (mkConst ``Bool) (toExpr obs.cached)
    logInfo m!"{n} command {obs.command} parser byte {obs.pos} cached {obs.cached}"
