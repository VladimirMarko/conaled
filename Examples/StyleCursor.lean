import Applications.Incremental.CursorSession
import Examples.StyleLinked

namespace StyleRepair.Linked.Cursor
open Incremental.Cursor Incremental.Linked

def layout : Layout Entry Problem where
  width e := e.line.text.utf8ByteSize + 1
  events e :=
    if e.block.isNone then [.unbound]
    else if e.line.token = .upper then [.oldSpelling] else []

theorem flat_eq (xs : List Entry) (n : Nat) :
    flat layout n xs = diagnostics n (xs.map Entry.line) (xs.map Entry.block) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [flat, ih]
    simp only [List.map_cons, diagnostics, layout, Nat.add_assoc]
    split_ifs <;> rfl

theorem byte_end (xs : List Entry) (n : Nat) :
    ((xs.map Entry.line).map Line.text).foldl (fun k x => k + x.utf8ByteSize + 1) n =
      n + extent layout xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.foldl_cons, ih, extent]
    simp only [layout, Nat.add_assoc]

abbrev Editor := State Binding layout

def openFile (d : Document) : Editor := load layout (store cache d)

def replay (d : Document) (qs : List Patch) : Editor :=
  qs.foldl (advance cache) (openFile d)

/-- Search one region. Both headers are a single ASCII character and LF. -/
def query (s : Editor) (k : Nat) : Tree.Search Problem :=
  let l := s.file.left.index.val
  if l.info.hits 2 k then l.seek 2 k
  else s.file.right.index.val.seek (2 + l.info.width + 2) k

theorem query_bound (s : Editor) (k : Nat) :
    (query s k).visits ≤ max s.file.left.index.val.height s.file.right.index.val.height := by
  unfold query
  dsimp only
  split
  · exact (Tree.visits_le ..).trans (le_max_left _ _)
  · exact (Tree.visits_le ..).trans (le_max_right _ _)

theorem issues (s : Editor) :
    (observe s.session).issues =
      flat layout 2 s.file.left.index.rows ++
      flat layout (2 + s.file.left.index.val.info.width + 2) s.file.right.index.rows := by
  rw [s.file.left.index.property.correct.width, flat_eq, flat_eq]
  have headerWidth (b : Binding) : (header b).utf8ByteSize = 1 := by
    match b with
    | none | some true | some false => rfl
  simp only [observe, State.session, File.page, Part.region, Page.map, Region.map,
    render, List.foldl_cons, headerWidth, Nat.zero_add, byte_end]
  rfl

theorem query_eq (s : Editor) (k : Nat) :
    (query s k).answer = first k (observe s.session).issues := by
  rw [issues]
  unfold query
  dsimp only
  rw [s.file.left.index.property.correct.hits]
  have l := s.file.left.index.property.seek_eq 2 k
  have r := s.file.right.index.property.seek_eq (2 + s.file.left.index.val.info.width + 2) k
  unfold first at *
  rw [List.find?_append]
  unfold Index.rows
  cases h : (flat layout 2 s.file.left.index.val.items).find? (fun p => decide (k ≤ p.1)) with
  | some p => simpa [h] using l
  | none => simpa [h] using r

theorem repack_eq (s : Editor) (qs : List Patch) (k : Nat) :
    (query (qs.foldl (advance cache) s.repack) k).answer =
      (query (qs.foldl (advance cache) s) k).answer := by
  rw [query_eq, query_eq, repack_history]

theorem replay_eq (d : Document) (qs : List Patch) :
    (replay d qs).session = repair d qs := by
  rw [replay, session_history, openFile, session_load]
  rfl

/-- At every prefix, the reply and revision identify the snapshot
of the independent full report on which the cursor was evaluated. -/
theorem correct (d : Document) (qs : List Patch) (k : Nat) :
    let s := replay d qs
    let answer := rebuild (edit d qs)
    (s.revision, s.reply, (query s k).answer) =
      (answer.revision, answer.reply, first k answer.issues) := by
  dsimp only
  rw [query_eq, ← Linked.correct, ← replay_eq]
  rfl

end StyleRepair.Linked.Cursor
