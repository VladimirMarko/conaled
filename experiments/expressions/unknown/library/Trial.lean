import Offer
open SquareKit SquareKit.PendingIndex SquareKit.ContextualPacket
open SquareKit.DependentPairTheoryTransport SquareKit.IndependentPacket

def offer := install "field" (.double (.successor (.var m)))
  ⟨"oak", .successor (.double (.var m))⟩ ⟨"ash", .double (.successor (.successor (.var m)))⟩ .first
