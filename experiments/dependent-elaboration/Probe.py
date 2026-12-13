"""Generate isolated #867 inputs from the checked pair and its imported definitions."""

from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=False)
pair = Path(__file__).with_name("Pair.lean").read_text()
components = Path("SquareKit/FiniteOverlap/CompositionComponents.lean").read_text()
header, block = pair.split("\n/-\n")
retry, tail = block.split("\n-/\n")
proof, ends = tail.split("\n", 1)
statement = header + "\n"
setup = "  have hsh := shiftNorm_component H K hij hjk x\n"
unfold = "  simp only [targetFace, appIso_trans, appIso_whiskerLeft, appIso_whiskerRight]\n"
typed = components.split("theorem targetFace_component")[1].split(":= by\n")[1].split(
    "  rw [shiftNorm_component"
)[0]


def write(name, text):
    (out / (name + ".lean")).write_text(text)


write("Retry", statement + retry + "\n" + ends)
write("Recovered", statement + tail)


def step(name, tactic, prepare=unfold, instrument=""):
    source = statement.replace("theorem replay", instrument + "theorem replay")
    write(name, source + setup + prepare + '  trace "before shift"\n  ' + tactic
          + '\n  trace "after shift"\n' + ends)


step("Single", "erw [hsh]")
step("Ordinary", "rw [hsh]")
step("Occurrence", "erw (occs := .pos [1]) [hsh]")
step("Early", "erw [hsh]", "")
step("Typed", "rw [hsh]", typed)

# Follow Meta/Tactic/Rewrite for a local equality without binders.
# No command here is intended to solve the remaining goal.
start = """open Lean Meta Elab Tactic in
local elab "measure_shift " h:ident : tactic => withMainContext do
  let mark (label : String) : TacticM Unit := do
    IO.println s!"{label} remaining {(← getRemainingHeartbeats) / 1000}"
  let target ← instantiateMVars (← getMainTarget)
  let id ← getFVarId h
  let some (ty, lhs, rhs) ← matchEq? (← id.getType) | throwError "expected equality"
  mark "before matching"
"""
phases = start + """  let body ← withTransparency .default <| kabstract target lhs
  mark "after matching"
  unless body.hasLooseBVars do throwError "no occurrence"
  let result ← instantiateMVars (body.instantiate1 rhs)
  let motive := Lean.mkLambda `_a .default ty body
  mark "before motive"
  Meta.check motive
  mark "after motive"
  Meta.check result
  mark "after result"
  throwError "probe complete"

"""
first = start.replace("(ty, lhs, rhs)", "(_, lhs, _)") + """  target.forEach fun z => do
    if !z.hasLooseBVars && z.toHeadIndex == lhs.toHeadIndex &&
        z.headNumArgs == lhs.headNumArgs then
      IO.println s!"candidate {← ppExpr z}"
      mark "before comparison"
      let matched ← withTransparency .default <| isDefEq z lhs
      throwError "first comparison returned {matched}"
  throwError "no candidate"

"""
step("Match", "measure_shift hsh", unfold, phases)
step("First", "measure_shift hsh", unfold, first)
step("NamedDefault", "measure_shift hsh", typed, phases)
step("NamedReducible", "measure_shift hsh", typed, phases.replace(
    "withTransparency .default", "withTransparency .reducible"))

# Drop the component lemmas, retaining the concrete transformation and
# the very first candidate. Only this reduction assumes the shift equation.
prefix = statement.split("theorem replay")[0].replace(
    "CompositionComponents", "PairComposition"
).replace(" GlobalPairEvaluation GlobalPairResolvedEvaluation", "")
shift = components[components.index("def shiftNorm :="):components.index("theorem shiftNorm_component")]
small = prefix + shift + """theorem checkFirst (_hsh : appIso (shiftNorm H K hij hjk) x = Iso.refl _) :
    appIso (GlobalPairClean.pastedNormalization (rawCompose H.toRawMap K.toRawMap) hij hjk) x =
    appIso (GlobalPairClean.pastedNormalization (rawCompose H.toRawMap K.toRawMap) hij hjk) x := by
"""
write("Reduced", small + "  erw [_hsh]\n" + ends)
write("Reflexive", small + "  rfl\n" + ends)

# Measure the same proof sites in separate files. Render the failure
# eagerly just as in preview, and restore the original goals before replay.
advice = Path(__file__).with_name("Advice.lean").read_text()
stock = """local elab "stock_error " e:ident : tactic => do
  let initial ← saveState
  let msg ← try
      withoutRecover <| evalTactic (← `(tactic| rw [($e)]))
      pure ""
    catch ex =>
      ex.toMessageData.toString
    finally
      initial.restore true
  unless msg.contains "motive is not type correct" do throwError "unexpected outcome"
  logInfo msg

"""
for mode in ["stock_error", "advise_subst", "direct"]:
    steps = ['  run_tac IO.println s!"entry {(← getRemainingHeartbeats) / 1000}"']
    if mode != "direct":
        steps += ["  " + mode + " e",
                  '  run_tac IO.println s!"message {(← getRemainingHeartbeats) / 1000}"']
    steps += ["  subst e", '  run_tac IO.println s!"edit {(← getRemainingHeartbeats) / 1000}"']
    source = advice.replace("variable {B : Type}", stock + "variable {B : Type}")
    write(mode, source.replace("  advise_subst e\n  subst e", "\n".join(steps)))
