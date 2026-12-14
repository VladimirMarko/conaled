import Applications.Sequences.AbstractFIFOSyntax

/-! Queue operations in the expression library, using the existing categorical
compiler and the list and symmetric-list simulations. -/
namespace SquareKit.Author
open Sequences Sequences.AbstractFIFO

abbrev Letter := Bool
abbrev Word := List Letter
abbrev Layout := Symmetric.SymList Letter
abbrev Edits := List (Command Letter)

def red : Letter := false
def blue : Letter := true
def done : Edits := []
def put (a : Letter) (w : Edits) : Edits := .enqueue a :: w
def pop (w : Edits) : Edits := .delete :: w
def emptyWord : Word := []
def emptyLayout : Layout := Symmetric.nilSL

def Represents (b : Layout) (x : Word) := (Symmetric.representation Letter).Rel b x
def Identical (xs ys : Word) := xs = ys

def reference (w : Edits) := run (lists Letter) w

private def execute {Q : Type} (ops : Ops Letter Q) (rel : Q → Word → Prop)
    (h : Simulation ops (lists Letter) rel) (w : Edits) (q : Q) : Q :=
  (CategoricalCompiler.compile
    (STLCRelations.target _ (Syntax.primitives ops rel h)) (Syntax.program w)).impl ((),q)

def layoutRun := execute (symmetric Letter) Represents (symmetric_correct Letter)
def listRun := execute (lists Letter) Identical (lists_correct Letter)

private theorem preserves {Q : Type} (ops : Ops Letter Q) (rel : Q → Word → Prop)
    (h : Simulation ops (lists Letter) rel) (w : Edits) (q : Q) (x : Word) (e : rel q x) :
    rel (execute ops rel h w q) (reference w x) := by
  unfold execute
  rw [Syntax.program_runs]
  exact h.run_preserves w e

theorem represented (w : Edits) (q : Layout) (x : Word) (e : Represents q x) :
    Represents (layoutRun w q) (reference w x) :=
  preserves _ _ (symmetric_correct Letter) w q x e

theorem identical (w : Edits) (q x : Word) (e : Identical q x) :
    Identical (listRun w q) (reference w x) :=
  preserves _ _ (lists_correct Letter) w q x e

/-- The first enqueue ensures the pending deletion has an element to remove. -/
theorem slide (a b : Letter) (tail : Edits) (x : Word) :
    reference (put a (put b (pop tail))) x =
      reference (put a (pop (put b tail))) x := by
  cases x <;> rfl

end SquareKit.Author
