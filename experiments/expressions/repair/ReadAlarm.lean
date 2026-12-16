import BuildIndex
open Lean Elab Command SquareKit.Internal.GraphEmission

elab "#readAlarm " pre:ident : command => do
  let some wanted ← IO.getEnv "SENSOR_OLEAN" | throwError "missing sensor path"
  let found ← findOLean `AuthorFile_Alarm
  unless (← IO.FS.realPath found) == (← IO.FS.realPath wanted) do throwError "shadowed sensor"
  let env ← importModules #[{module := `AuthorFile_Alarm}] {}
  let mut keys : Array Name := #[]
  for n in [`Projects.P_Alarm.user_run,`Projects.P_Alarm.user_expected,`Projects.P_Alarm.user_correct,
    `Projects.P_Alarm.user_env, `Projects.P_Alarm.user_relay] do
    let some ci := env.find? n | continue
    keys := keys.push n
    install (pre.getId ++ n) (mkConst ``ConstantInfo) (← ofExcept (quoteRow ci))
    install (pre.getId ++ `children ++ n) (mkApp (mkConst ``List [.zero]) (mkConst ``Name))
      (toExpr (Frontier.children ci))
  install (pre.getId ++ `keys) (mkApp (mkConst ``List [.zero]) (mkConst ``Name)) (toExpr keys.toList)
