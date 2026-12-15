import Lean
import Invoke

open Lean Elab Command

private def selection (env : Environment) (n : Name) : String :=
  match getExternAttrData? env n with
  | none => "-"
  | some data =>
    match getExternEntryFor data `c with
    | none => "other"
    | some (.standard _ fn) => s!"symbol:{fn}"
    | some (.inline _ code) => s!"inline:{code}"
    | some (.adhoc _) => "adhoc"
    | some .opaque => "opaque"

run_cmd do
  let env ← getEnv
  for n in [``WordVM.supply, ``WordVM.proxy, ``WordVM.via, ``WordVM.call, ``WordVM.harmless,
            ``WordVM.backwards, ``WordVM.empty, ``WordVM.invoke, ``WordVM.request,
            ``WordVM.run, ``WordVM.step, ``List.append, ``String.append,
            `WordVM.keep, `WordVM.switch, `WordVM.latent] do
    if (env.find? n).isSome then
      let impl := (Compiler.getImplementedBy? env n).getD .anonymous
      let simp := ((Compiler.CSimp.ext.getState env).map.find? n).map (·.toDeclName)
      IO.println s!"{n} {impl} {simp.getD .anonymous} {selection env n}"
