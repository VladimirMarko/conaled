import CheckPull
import Lean
set_option autoImplicit false
set_option warningAsError true
open Lean InstalledPull
run_meta do
  for name in [``result, ``certified, ``publish] do
    let some v := (← getConstInfo name).value? (allowOpaque := true) | throwError "no body"
    for dep in v.getUsedConstants do
      logInfo m!"{name} uses {dep}"
      if dep.toString.endsWith ".restore" then
        let some body := (← getConstInfo dep).value? (allowOpaque := true) | throwError "unavailable"
        logInfo m!"proof {body}"
