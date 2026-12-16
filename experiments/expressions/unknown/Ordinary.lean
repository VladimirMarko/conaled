import Offer
open SquareKit SquareKit.PendingIndex SquareKit.ContextualPacket
open SquareKit.DependentPairTheoryTransport SquareKit.IndependentPacket

def plan : Plan :=
  ⟨"field", .successor (.double (.var m)), ⟨"red", .double (.var m)⟩, ⟨"blue", .var m⟩⟩

def offer : Offer :=
  ⟨explicit plan .second
    (native (.successor (.double (.double (.var m)))))
    (native (.successor (.double (.var m)))),
   .double (.var m), designated (.double (.var m))⟩
