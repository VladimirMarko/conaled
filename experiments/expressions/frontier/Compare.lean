import Call
import Explain

namespace Supplier
open Lean Frontier AuthorSource SquareKit.Author

def roots := [``SquareKit.Author.pushTail]
noncomputable def reference : Snapshot := fun n => Before.items.lookup n
noncomputable def installed : Snapshot := fun n => After.items.lookup n

/-- The same root was used in both source validation and separate capture.
Both are data. Their association with a loaded library is still external. -/
theorem link :
    reference ``pushTail = base ``pushTail ∧ installed ``pushTail = live ``pushTail := by
  constructor <;> rfl

theorem direct :
    pinned Base.SquareKit.Author.pushTail Live.SquareKit.Author.pushTail = true := by
  decide +kernel

theorem member : ∀ n ∈ roots, n ∈ Before.keys := by
  intro n h
  have : n = ``pushTail := List.mem_singleton.mp h
  subst n
  decide +kernel

/-- Both the independent source comparison and the structural test can
be reused by a consumer retaining their respective observations. -/
theorem reuse {b l : Snapshot}
    (source : ∀ e ∈ Live.entries, Visible base live b l e)
    {a d : Snapshot} (left : ∀ n ∈ Before.keys, reference n = a n)
    (right : ∀ n ∈ Before.keys, installed n = d n) :
    check b l current.toUTF8 = .ok ⟨.once, 53⟩ ∧
    verify reference installed roots [] Before.keys = verify a d roots [] Before.keys :=
  ⟨transported source, visible left right roots []⟩

end Supplier
