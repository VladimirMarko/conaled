import Entry

open Trial PacketParser PacketParser.Quotient PacketReplay
open LanguageWitnesses.ParserSession SquareKit.FiniteService

namespace CallerChecks

#guard want = Mode.exact
#guard preference = some selected
#guard preference ≠ some (!selected)
#guard Linked selected selected .exact image
#guard ¬ Checks (packet (!selected)) .exact .exact image
#guard ¬ Linked selected (!selected) .exact image

def continuation : List Request :=
  [.feedChunk [false,true] 1, .inspect, .finish, .feedChunk [true] 1]

def agrees (p : Bool) : Bool :=
  let result := invoke (migrate (1,false)) continuation
  let a := some (false,p)
  decide ((result.1, restore result.2) =
    ([(a,[true],.exhausted), (a,[],.waiting), (a,[],.finished),
      (a,[true],.finished)], 2, true))

#guard preference.map agrees = some true
#guard !agrees (!selected)
#guard Mode.branch.view (successes true [true,false]) =
       Mode.branch.view (successes false [true,false])

#guard (invoke (migrate (1,true)) continuation).1 =
  [(none,[false,true],.finished), (none,[],.finished),
   (none,[],.finished), (none,[true],.finished)]
#guard restore (invoke (migrate (1,true)) continuation).2 = (1,true)
#guard (invoke (migrate (2,false)) [.feedChunk [true] 1]).1 =
  [(none,[],.waiting)]
#guard restore (migrate (17,true)) = (17,true)

example (p : Bool) (hp : preference = some p)
    (old : Raw) (s : Source) (hs : old = encodeState s) (is : List Request) :
    invoke (migrate old) is =
      Prod.map id (save ∘ encodeState)
        (run (referenceRun (ordinary p)) s is) :=
  Trial.resumed p hp old s hs is

example :
    invoke (migrate (1,false)) continuation =
      Prod.map id (save ∘ encodeState)
        (run (referenceRun (ordinary selected)) ([true],false) continuation) :=
  Trial.resumed selected resolution (1,false) ([true],false) rfl continuation

end CallerChecks
