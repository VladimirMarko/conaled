import Examples.QueueLibrary

namespace SquareKit.Author
open Sequences.AbstractFIFO

abbrev QueueOn (Q : Type) := Ops Letter Q
def words : QueueOn Word := lists Letter
def layouts : QueueOn Layout := symmetric Letter

def lastIn (Q : Type) (ops : QueueOn Q) (b : Letter) (q : Q) := ops.snoc b q

/-- Case analysis returns an arbitrary result and supplies the tail only at a head. -/
def byFront (Q A : Type) (ops : QueueOn Q) (z : A) (k : Letter → Q → A) (q : Q) :=
  match ops.head q with
  | none => z
  | some b => k b (ops.tail q)

theorem front_related {Q R A B : Type} {ops : QueueOn Q} {ops' : QueueOn R}
    {rel : Q → R → Prop} (h : Simulation ops ops' rel) (out : A → B → Prop)
    {a : A} {b : B} (zero : out a b) {k : Letter → Q → A} {f : Letter → R → B}
    (step : ∀ i x y, rel x y → out (k i x) (f i y))
    {x : Q} {y : R} (xy : rel x y) :
    out (byFront Q A ops a k x) (byFront R B ops' b f y) := by
  unfold byFront
  rw [h.head x y xy]
  cases ops'.head y with
  | none => exact zero
  | some i => exact step i _ _ (h.tail _ _ xy)

theorem initialized : Represents emptyLayout emptyWord := (symmetric_correct Letter).empty

theorem enqueued (i : Letter) (x : Layout) (y : Word) (e : Represents x y) :
    Represents (lastIn Layout layouts i x) (lastIn Word words i y) :=
  (symmetric_correct Letter).snoc i _ _ e

theorem inspected (a : Layout) (b : Word) (zero : Represents a b)
    (k : Letter → Layout → Layout) (f : Letter → Word → Word)
    (step : ∀ i x y, Represents x y → Represents (k i x) (f i y))
    (x : Layout) (y : Word) (e : Represents x y) :
    Represents (byFront Layout Layout layouts a k x) (byFront Word Word words b f y) :=
  front_related (symmetric_correct Letter) Represents zero step e

end SquareKit.Author
