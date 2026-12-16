import Author
open SquareKit SquareKit.ContextualPacket SquareKit.IndependentPacket
open SquareKit.DependentPairTypedClient SquareKit.DependentPairTheoryTransport

def plan : Plan :=
  ⟨"field", .double (.successor (.successor (.double (.var m)))),
    ⟨"pine", .successor (.successor (.double (.double (.var m))))⟩,
    ⟨"slate", .double (.double (.double (.successor (.var m))))⟩⟩

def answer := explicit plan .second
  (native (.double (.successor (.successor (.double
    (.successor (.successor (.double (.double (.var m))))))))))
  (native (.double (.successor (.successor (.double
    (.double (.double (.double (.successor (.var m))))))))))
