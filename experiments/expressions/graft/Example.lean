import Author
open SquareKit SquareKit.ContextualPacket SquareKit.IndependentPacket
open SquareKit.DependentPairTypedClient SquareKit.DependentPairTheoryTransport

def plan : Plan :=
  ⟨"field", .successor (.var m), ⟨"red", .double (.var m)⟩, ⟨"blue", .var m⟩⟩

def answer := explicit plan .second
  (native (.successor (.double (.var m))))
  (native (.successor (.var m)))
