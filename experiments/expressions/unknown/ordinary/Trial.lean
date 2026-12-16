import Offer
open SquareKit SquareKit.PendingIndex SquareKit.ContextualPacket
open SquareKit.DependentPairTheoryTransport SquareKit.IndependentPacket

def plan : Plan :=
  ⟨"field", .successor (.double (.successor (.var m))),
    ⟨"oak", .successor (.double (.var m))⟩,
    ⟨"ash", .double (.successor (.successor (.var m)))⟩⟩

def offer : Offer :=
  ⟨explicit plan .first
    (native (.successor (.double (.successor (.successor (.double (.var m)))))))
    (native (.successor (.double (.successor (.double (.successor (.successor (.var m)))))))),
   .double (.successor (.var m)), designated (.double (.successor (.var m)))⟩
