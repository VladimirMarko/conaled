import Applications.Sequences.AbstractFIFO
import SquareKit.PartialLoop

/-! Shared interface for the FIFO trial. No accounting law supplied. -/
namespace QueueInput
open Sequences Symmetric

abbrev Q := {s : SymList Int // Inv s}
def make (xs : List Int) : Q := ⟨toSL xs, inv_toSL xs⟩
def view (q : Q) := fromSL q.val
def peek (q : Q) := headSL q.val
def pop (q : Q) : Q := ⟨tailSL q.val, inv_tailSL _ q.property⟩
def push (q : Q) (x : Int) : Q := ⟨snocSL x q.val, inv_snocSL _ _⟩

theorem view_make (xs : List Int) : view (make xs) = xs := fromSL_toSL xs
theorem peek_view (q : Q) : peek q = (view q).head? :=
  (AbstractFIFO.symmetric_correct Int).head q.val (view q) ⟨q.property,rfl⟩
theorem view_pop (q : Q) : view (pop q) = (view q).tail :=
  ((AbstractFIFO.symmetric_correct Int).tail q.val (view q) ⟨q.property,rfl⟩).2
theorem view_push (q : Q) (x : Int) : view (push q x) = view q ++ [x] :=
  ((AbstractFIFO.symmetric_correct Int).snoc x q.val (view q) ⟨q.property,rfl⟩).2

abbrev Raw := List Int × Int
abbrev Packed := Q × Int
abbrev Policy := Int → Option Int

def decode (s : Packed) : Raw := (view s.1, s.2 - (view s.1).sum)
def start (xs : List Int) (a : Int) : Packed := (make xs, a + xs.sum)
def special (x : Int) : Option Int := if x == 2 then some 3 else none

end QueueInput
