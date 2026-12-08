import Baseline
import CandidateClosure
import CandidateDependent
import CandidateComposition

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if (Name.mkSimple "IndependentCaller").isPrefixOf name then
      count := count + 1
      let axioms ← liftCoreM <| collectAxioms name
      for ax in axioms do
        unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
          throwError "Forbidden axiom {ax} in {name}"
  logInfo m!"Audited {count} IndependentCaller declarations"
