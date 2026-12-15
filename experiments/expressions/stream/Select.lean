import AuthorFile_Stream
import Lean

namespace PrefixTrial.Select
open Projects Projects.P_Pattern Projects.P_Policy
open LanguageWitnesses.IndexedCompositional IndexedParserCompositionExamples

def expectedRun (r : Request) : Result :=
  deliver (Author.build P_Policy.user_choose user_move user_start user_term) r

def expectedTerm (n : Nat) : Author.Tree user_sequence n :=
  localTerm (P_Pattern.user_choose n) (user_body n)

def expectedBody (n : Nat) : Author.Inside user_token user_sequence n :=
  concatTerm (starTerm (Author.bound user_token n)) (Author.bound user_token n)

open Lean in
run_cmd do
  let env ← getEnv
  for (actual, expected) in [(``P_Stream.user_run, ``expectedRun), (``user_term, ``expectedTerm),
      (``user_body, ``expectedBody)] do
    let some (.defnInfo lhs) := env.find? actual | throwError "missing {actual}"
    let some (.defnInfo rhs) := env.find? expected | throwError "missing {expected}"
    unless lhs.value == rhs.value do throwError "selection mismatch {actual}"

end PrefixTrial.Select
