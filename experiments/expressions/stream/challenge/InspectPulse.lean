import Agreement
import Select

namespace PulseReference.Inspect
open PrefixTrial Projects Projects.P_PulsePolicy
open LanguageWitnesses LanguageWitnesses.IndexedCompositional IndexedParserCompositionExamples

def direct (r : Request) : Result := deliver (compiled Pulse.choose Pulse.move Pulse.start) r

def entry : AuthorProject.Entry Request Result :=
  ⟨Pulse.run, fun r a => a = Pulse.expected r, Pulse.law, parse, showResult⟩

def fromProject (r : Request) : Result :=
  deliver (Author.build user_choose user_move user_start P_Pattern.user_term) r

def term (n : Nat) : Body Source (U,n) := localTerm (packet n) (repeatLast n)

def body (n : Nat) : Body (More (T,n) Source) (U,n) :=
  concatTerm (starTerm (.leaf .newest)) (.leaf .newest)

open Lean in
run_cmd do
  let env ← getEnv
  for (actual, expected) in [(``Pulse.run,``direct), (``Pulse.entry,``entry),
      (``P_Pulse.user_run,``fromProject), (``expression,``term), (``repeatLast,``body)] do
    let some (.defnInfo lhs) := env.find? actual | throwError "missing {actual}"
    let some (.defnInfo rhs) := env.find? expected | throwError "missing {expected}"
    unless lhs.value == rhs.value do throwError "selection mismatch {actual}"

end PulseReference.Inspect
