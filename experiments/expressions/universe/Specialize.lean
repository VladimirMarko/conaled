import Examples.LevelChoices
import Check
import Library

open Lean AuthorSource SquareKit.Internal

namespace Occurrence

def specialize (env : Environment) (us : List Level) : IO Unit := do
  let some d := env.find? `SquareKit.Author.swapped | throw (IO.userError "missing swapped")
  let some v := d.value? true | throw (IO.userError "missing value")
  unless d.levelParams == [`u,`v] && us.length == 2 do throw (IO.userError "wrong parameters")
  let some src := CoreSyntax.Expr.ofLean v | throw (IO.userError "decode")
  let ls := CoreSyntax.Symbols.universes fun u => u.instantiateParams d.levelParams us
  let changed := src.mapSymbols ls
  let some host := CoreSyntax.Expr.ofLean (v.instantiateLevelParams d.levelParams us)
    | throw (IO.userError "decode after instantiation")
  unless changed = host do throw (IO.userError "specialization differs")
  let .lam (.sort a) (.lam (.sort b) (.lam _ (.lam _ (.app (.app (.app (.app
      (.const `SquareKit.Author.pickAt levels) (.bvar 2)) (.bvar 3)) (.bvar 0)) (.bvar 1))))) := changed
    | throw (IO.userError "swapped structure")
  unless levels = us.reverse ∧ [a,b] = us.map Level.succ do throw (IO.userError "wrong instantiation")
  IO.println s!"{us} -> {levels}"

def adapters (env : Environment) : IO Unit := do
  for (name, target, expected) in [
      (`SquareKit.Author.noneSmall, `SquareKit.Author.eliminateNone, [Level.zero]),
      (`SquareKit.Author.noneLarge, `SquareKit.Author.eliminateNone, [.succ .zero]),
      (`SquareKit.Author.pairSL, `SquareKit.Author.pairAt, [.zero,.succ .zero]),
      (`SquareKit.Author.pairLS, `SquareKit.Author.pairAt, [.succ .zero,.zero]),
      (`SquareKit.Author.pickSL, `SquareKit.Author.pickAt, [.zero,.succ .zero]),
      (`SquareKit.Author.pickLS, `SquareKit.Author.pickAt, [.succ .zero,.zero])] do
    let some (.defnInfo d) := env.find? name | throw (IO.userError s!"missing {name}")
    let wanted := mkConst target expected
    let term := match d.value with
      | .lam _ _ (.app f (.bvar 0)) .default => f
      | f => f
    unless GraphArtifactEquality.exprEq term wanted do throw (IO.userError s!"adapter {name}")
    IO.println s!"{name} calls {target} {expected}"

end Occurrence

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Library}] {}
  let z := Level.zero
  let s := Level.succ z
  for us in [[z,z],[z,s],[s,z]] do Occurrence.specialize env us
  Occurrence.adapters env
  let raw := Level.max z s
  unless raw ≠ s ∧ raw.isEquiv s = true do throw (IO.userError "level expressions")
  let prior := LevelChoices.resultLevel
  let next := prior.instantiateParams [`u] [z]
  let syntaxOnly := CoreSyntax.replaceParams (fun _ => z) prior
  unless next = z ∧ syntaxOnly ≠ next ∧ syntaxOnly.isEquiv next = true do
    throw (IO.userError "expected a simplified result level")
  IO.println s!"raw {syntaxOnly} host {next}"
