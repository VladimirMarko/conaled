import Accept

open Supplier Frontier SquareKit.Author Display

/-- The structural and behavioral obligations are separate. -/
theorem receipt :
    AuthorSource.check base live current.toUTF8 = .ok ⟨.once, 53⟩ ∧
    (∀ n, Reach installed roots [] n → Same reference installed n) ∧
    request pushTail [true,true] = expected [true,true] :=
  ⟨success, fun n h => whole n ((equivalent checked n).mpr h), result _⟩
