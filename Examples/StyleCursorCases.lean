import Examples.StyleCursor
import Examples.StyleLinkedCases

namespace StyleRepair.Linked.Cursor
open Incremental.Cursor Incremental.Linked

def answer (d : Document) (qs : List Patch) (k : Nat) :=
  let s := replay d qs
  (s.revision, s.reply, (query s k).answer)

example : answer file [humanEdit, across 0] 13 = (1, .stale, some (13, .oldSpelling)) :=
  (correct file _ 13).trans (by decide)

example : answer file [humanEdit, across 0, across 1] 10 =
    (2, .accepted, some (21, .oldSpelling)) :=
  (correct file _ 10).trans (by decide)

example : answer file [remove, missing] 0 = (1, .missing, some (16, .oldSpelling)) ∧
    answer file [remove, missing, retry, clear] 13 = (3, .accepted, some (14, .unbound)) :=
  by decide

def sheet (left right : List Line) : Document :=
  ⟨0, ⟨⟨none, left⟩, ⟨none, right⟩⟩, .accepted⟩

def upper : Line := ⟨.upper, []⟩
def lower : Line := ⟨.stamp, []⟩
def eight := List.replicate 8 upper
def dense := sheet eight eight
def accent : Patch := ⟨0, .amend .left 0 ['é']⟩

-- The first record starts at 2. The two bytes of é occupy 3 and 4.
example : (query (replay dense [accent]) 4).answer = some (6, .oldSpelling) ∧
    (query (replay dense [accent]) 6).answer = some (6, .oldSpelling) ∧
    (query (replay dense [accent]) 37).answer = none ∧
    (query (openFile (sheet [lower] [])) 0).answer = none := by decide

-- Stable marks A and B in the fixture distinguish the occurrences.
-- After the prepend, byte 2 still reports a warning but belongs to B.
example :
    let a : Line := ⟨.upper, ['A']⟩
    let b : Line := ⟨.upper, ['B']⟩
    let d := sheet [a] []
    let qs : List Patch := [⟨0, .insert .left b⟩, ⟨0, .delete .left 0⟩]
    let s := replay d qs
    s.reply = .stale ∧
    s.file.left.index.rows.map Entry.line = [b, a] ∧
    (query s 2).answer = (query (openFile d) 2).answer ∧
    (query s 3).answer = some (5, .oldSpelling) := by decide

def profile (s : Editor) (p : Patch) := Incremental.Cursor.work s p

example : profile (openFile dense) accent = ⟨8, 3, 1, 0⟩ ∧
    profile (replay file [humanEdit]) (across 0) = ⟨0, 0, 0, 0⟩ ∧
    profile (replay file [humanEdit]) (across 1) = ⟨6, 3, 1, 1⟩ ∧
    profile (replay file [remove, missing, retry]) clear = ⟨5, 2, 3, 3⟩ := by decide

-- Editing the leftmost item shifts an untouched eight-warning suffix.
example :
    let s := replay dense [accent]
    let r := s.file.right.index.val
    r.nodes = 15 ∧ r.height = 4 ∧ r.info.count = 8 ∧
    query s 4 = ⟨some (6, .oldSpelling), 4⟩ ∧
    query s 20 = ⟨some (22, .oldSpelling), 4⟩ ∧
    (rebuild (edit dense [accent])).issues.length = 16 := by decide

-- Same code, byte count, warning count and last warning. Discarding
-- the internal distribution of warnings loses the result at cursor zero.
example :
    let a := sheet [upper, lower, upper] []
    let b := sheet [lower, upper, upper] []
    (rebuild a).blocks = (rebuild b).blocks ∧
    (rebuild a).issues.length = (rebuild b).issues.length ∧
    (openFile a).file.left.index.val.info = (openFile b).file.left.index.val.info ∧
    (query (openFile a) 0).answer = some (2, .oldSpelling) ∧
    (query (openFile b) 0).answer = some (4, .oldSpelling) := by decide

def inserts (n : Nat) : List Patch :=
  (List.range n).map fun i => ⟨i, .insert .right upper⟩

example :
    let s := replay (sheet [] []) (inserts 8)
    let t := openFile (sheet [] eight)
    s.file.right.index.rows = t.file.right.index.rows ∧
    query s 18 = ⟨some (18, .oldSpelling), 8⟩ ∧
    query t 18 = ⟨some (18, .oldSpelling), 4⟩ := by decide

example :
    let s := replay (sheet [] []) (inserts 8)
    s.file.right.index.val.info = s.repack.file.right.index.val.info ∧
    (query s.repack 18).answer = (query s 18).answer ∧
    (query s.repack 18).visits = 4 := by
  intro s
  exact ⟨(Index.same_info (Index.rows_repack s.file.right.index)).symm,
    repack_eq s [] 18, by decide⟩

end StyleRepair.Linked.Cursor
