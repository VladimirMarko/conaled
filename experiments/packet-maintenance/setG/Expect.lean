import Entry

open Trial Examples.Lexical PacketParser PacketParser.Quotient PacketReplay

#guard lookup =
  (.found (.provider "extra") "Provider" "second" 1,
    [(.entry .localName "entry", .alias "pick"),
     (.entry .localName "pick", .absent),
     (.order, .order ["extra", "base"]),
     (.entry (.provider "extra") "pick", .direct "Provider" "second" 1)])
#guard table (.entry (.provider "base") "pick") = .direct "Provider" "first" 1
#guard (preference, selected, want) = (some false, false, Mode.branch)
#guard chosen selected [true,false] = some (false,false)

example : Checks (packet true) .branch .branch image ∧
    ¬ Linked false true .branch image := by decide

example (r : Raw) : (migrate r).fields = r := migration r

#guard invoke (migrate (1,false)) (interruption.drop 1) =
  ([(none, [], .waiting), (none, [false], .exhausted),
    (some (false,false), [], .waiting), (some (false,false), [], .finished),
    (some (false,false), [true], .finished)], ⟨(2,true)⟩)

#guard invoke (migrate (1,true)) (interruption.drop 1) =
  ([(none, [], .finished), (none, [false], .finished), (none, [false], .finished),
    (none, [], .finished), (none, [true], .finished)], ⟨(1,true)⟩)
