import Examples.SharedReplay

/-! Typed references to row fragments. Resolution checks the route.
The report checks proof transfer and the model. -/
namespace SquareKit.FiniteTheory.Shared

structure Stage where
  ops : String
  laws : String

structure Image (s t : Stage) where
  key : String

structure Assignment (s t : Stage) (i : Image s t) where
  key : String

/-- Reassemble a typed route using the existing structured path checks.
Stage, arrow, query and model names must be distinct in the new book. -/
def staged (s m t : Stage) (f : Image s m) (p : Assignment s m f)
    (g : Image m t) (q : Assignment m t g) (parts : Book) (query : Query) :
    Except String Run := do
  let mut book : Book := []
  for a in [s,m,t] do
    book ← insert book a.ops (.theory (← parts.fragment a.ops) (← parts.fragment a.laws))
  book ← insert book f.key (.arrow s.ops m.ops (← parts.fragment f.key) (← parts.fragment p.key))
  book ← insert book g.key (.arrow m.ops t.ops (← parts.fragment g.key) (← parts.fragment q.key))
  book ← insert book query.model (← fetch parts query.model)
  book ← insert book query.path (.via f.key g.key)
  book.resolve query

end SquareKit.FiniteTheory.Shared
