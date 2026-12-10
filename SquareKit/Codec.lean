/-! Total encoding with rejecting decoding and exact recovery on admitted values. -/
namespace SquareKit

/-- A codec need not accept every representation. Every encoded value is
accepted and recovered exactly, including representation-specific data. -/
structure Codec (C B : Type) where
  encode : C → B
  decode : B → Option C
  roundtrip : ∀ c, decode (encode c) = some c

end SquareKit
