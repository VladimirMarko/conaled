import Keep
import Lean.Util.NumObjs

namespace FirstOrderCompiler.Support
open Resources.FoldCompiler StackMachine Example

def report (k : Nat) : IO Unit := do
  let initial := withDead k
  let s := compact policy initial (admitted k)
  let before := (compileCode initial []).instructions
  let after := (compileCode s []).instructions
  let rebuilt := if k ≤ 12 then (reduce policy initial).map steps else none
  IO.println s!"{k} {before} {after} {rebuilt} {bodyCost (fun _ => 1) s}"

#eval [0,1,4,8,12,32,64].forM report
/-- Separate translation from compilation and one traversal of the program.
The input is prepared by the caller. Proof arguments erase. -/
@[noinline] def sample {P : Ty → Ty → Type} (name : String) (n : Nat) (build : Unit → Option (Term P [.base] .base)) : IO Unit := do
  let start ← IO.monoNanosNow
  let some t := build () | throw (IO.userError "unexpected rejection")
  let ready ← IO.monoNanosNow
  let count := (compileCode t []).instructions
  let done ← IO.monoNanosNow
  IO.println s!"{name} {n} {count} translate {ready - start} ns emit {done - ready} ns"

#eval show IO Unit from do
  for n in [4,8,12,32,64] do
    let t := withDead n
    let input := original n
    sample "literal" n (fun _ => literal policy input)
    sample "compact" n (fun _ => some (compact policy t (admitted n)))
    if n ≤ 12 then sample "reduce" n (fun _ => reduce policy t)

@[noinline] def deep (n : Nat) (t : Term Deep.Offer [.base] .base) (h : check Deep.policy t) :
    IO Unit := do
  sample "deep-original" n (fun _ => some t)
  sample "deep-compact" n (fun _ => some (compact Deep.policy t h))
  sample "deep-reduced" n (fun _ => reduce Deep.policy t)

#eval [0, 4, 16, 64].forM fun n => deep n (Deep.dead n) (by rfl)

open Capability Capability.Partial AuthorText in
@[noinline] def author (name : String) (t : Recipe user_profile) (h : check allowed t) : IO Unit := do
  sample (name ++ "-original") 0 (fun _ => some t)
  sample (name ++ "-compact") 0 (fun _ => some (compact allowed t h))
  sample (name ++ "-reduced") 0 (fun _ => reduce allowed t)

#eval author "old" Capability.Partial.old (by rfl)
#eval author "dead" Capability.Partial.dead (by rfl)


open Lean in
run_cmd do
  for name in [``sound,``Capability.Partial.compiled,``prune,``prune_eval,``compact_sound,``compact_cost,``Example.retained,
      ``Example.overhead,``Deep.after,``Capability.Partial.replay] do
    let some info := (← getEnv).find? name | throwError "missing {name}"
    let some body := info.value? true | throwError "missing body {name}"
    let ty ← info.type.numObjs
    let size ← body.numObjs
    logInfo m!"{name} {ty} {size}"
end FirstOrderCompiler.Support
