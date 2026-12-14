import Examples.StyleLinked
import Examples.StyleRepairs

namespace StyleRepair.Linked

open Incremental.Linked

def file : Document :=
  ⟨0, ⟨⟨some true, [⟨.named, " A".toList⟩, ⟨.named, " B".toList⟩, ⟨.upper, []⟩]⟩,
       ⟨some false, [⟨.named, " C".toList⟩, ⟨.upper, []⟩]⟩⟩, .accepted⟩

def humanEdit : Patch := ⟨0, .amend .left 0 " long".toList⟩
def across (n : Nat) : Patch := ⟨n, .move .left 1 .right⟩
def remove : Patch := ⟨0, .delete .left 2⟩
def missing : Patch := ⟨1, .move .left 2 .right⟩
def retry : Patch := ⟨1, .insert .right ⟨.upper, []⟩⟩
def clear : Patch := ⟨2, .rebind .right none⟩

def output (qs : List Patch) := observe (repair file qs)

example : (output []).issues = [(10, .oldSpelling), (18, .oldSpelling)] ∧
    (output [humanEdit]).issues = [(13, .oldSpelling), (21, .oldSpelling)] ∧
    (output [humanEdit]).blocks = (output []).blocks := by decide

example : output [humanEdit, across 0] = { output [humanEdit] with reply := .stale } := by
  decide

/-- The user reaffirms the target on revision 1. Reusing the old second
block after moving would give a blue mark instead of plain. -/
example : output [humanEdit, across 0, across 1] =
    ⟨2, .accepted, ["1", "x long", "S", "0", "x B", "x C", "S"],
      [some (.literal true), some .readStyle, some (.literal false),
       some (.literal false), some .readStyle],
      [(9, .oldSpelling), (21, .oldSpelling)]⟩ :=
  (correct file _).trans (by decide)

example : (output []).blocks[1]? ≠ (output [across 0]).blocks[2]? := by decide

example : output [remove, missing] = { output [remove] with reply := .missing } ∧
    (output [remove, missing, retry]).records = ["1", "x A", "x B", "0", "S", "x C", "S"] :=
  by decide

example : (output [remove, missing, retry, clear]).issues =
    [(12, .oldSpelling), (14, .unbound), (18, .oldSpelling)] := by decide

-- An index in an unrelated session is not authenticated by a revision.
example : (output [remove, across 1]).reply = .accepted ∧
    (output [humanEdit, across 1]).reply = .accepted ∧
    (output [remove, across 1]).records ≠ (output [humanEdit, across 1]).records := by decide

/-- A whole replacement still visits both regions. Check the earlier
two-pass realization on the same right-hand move and shadowing binding. -/
def asProgram (t : Region Binding Line) := program t.context t.items

example :
    let after := (edit file [across 0]).page.right
    result false (asProgram file.page.right) [asProgram after] =
      (output [across 0]).blocks.drop 2 ∧
    actions false (asProgram file.page.right) (asProgram after) =
      ([.reuse, .miss, .cold], [.reuse, .miss, .cold]) := by decide

def cost (qs : List Patch) (q : Patch) := work cache (repair file qs) q

example : cost [] humanEdit = ⟨1, 1, 0, 5⟩ ∧
    cost [humanEdit] (across 0) = ⟨0, 0, 0, 5⟩ ∧
    cost [humanEdit] (across 1) = ⟨2, 2, 1, 5⟩ ∧
    cost [] remove = ⟨3, 3, 0, 4⟩ ∧
    cost [remove] missing = ⟨2, 0, 0, 4⟩ ∧
    cost [remove, missing] retry = ⟨0, 0, 1, 5⟩ ∧
    cost [remove, missing, retry] clear = ⟨0, 0, 3, 5⟩ := by decide

/-- Equal code and revision do not identify the retained source. The
same move into a different context makes the difference executable. -/
def one (op : Token) : Document :=
  ⟨0, ⟨⟨some true, [⟨op, []⟩]⟩, ⟨some false, []⟩⟩, .accepted⟩

def cross : Patch := ⟨0, .move .left 0 .right⟩

example : (rebuild (one .blue)).blocks = (rebuild (one .named)).blocks ∧
    (observe (repair (one .blue) [cross])).blocks ≠
      (observe (repair (one .named) [cross])).blocks := by decide

end StyleRepair.Linked
