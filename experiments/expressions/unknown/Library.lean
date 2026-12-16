import Offer
open SquareKit SquareKit.PendingIndex SquareKit.ContextualPacket
open SquareKit.DependentPairTheoryTransport SquareKit.IndependentPacket

def offer := install "field" (.double (.var m))
  ⟨"red", .double (.var m)⟩ ⟨"blue", .var m⟩ .second
