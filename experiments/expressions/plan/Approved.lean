import Fence
open Lean

run_cmd do
  let env ← importModules #[{module := `LawClient}] {}
  let start ← IO.monoNanosNow
  let (ns,es) ← ofExcept (Fence.scan env)
  let mid ← IO.monoNanosNow
  IO.println s!"closure {ns.length} stops {es.length} discovery {mid-start} ns"
  install `pinned (toTypeExpr (List Name)) (toExpr ns)
  install `stops (toTypeExpr (List Name)) (toExpr es)
  for n in ns do
    let some info := env.find? n | throwError "missing {n}"
    install (`Approved ++ n) (mkConst ``ConstantInfo) (← ofExcept (recordExpr info))
  IO.println s!"quote {(← IO.monoNanosNow)-mid} ns"
