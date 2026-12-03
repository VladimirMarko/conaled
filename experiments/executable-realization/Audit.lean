import Negative
import Lean.Util.CollectAxioms
import Lean.DeclarationRange

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let owned := #[`Squares, `Realization, `Examples, `Negative]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    if !owned.contains env.header.moduleNames[index.toNat]! then continue
    if info.isUnsafe then
      if (declRangeExt.find? env name).isSome then
        throwError "User-written unsafe declaration: {name}"
      continue
    count := count + 1
    for ax in ← Lean.collectAxioms name do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Forbidden axiom {ax} in {name}"
      used := used.insert ax
  unless count > 0 do throwError "Empty experiment audit"
  logInfo m!"Audited {count} safe declarations; axioms: {used.toArray}"
