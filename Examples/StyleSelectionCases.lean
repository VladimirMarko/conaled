import Examples.StyleSelection
import Examples.StyleCursorCases

namespace StyleRepair.Linked.Cursor
open Incremental.Cursor Incremental.Linked Incremental.Selection

def useX : Line := ⟨.named, []⟩
def twins : Document := ⟨0, ⟨⟨none, [useX, useX]⟩, ⟨some true, [useX]⟩⟩, .accepted⟩
def second : Address := (.left, 1)
def annotate : Patch := ⟨0, .amend .left 0 ['é']⟩
def trip : List Patch :=
  [annotate, across 0, missing, across 1, clear, ⟨3, .amend .right 0 ['!']⟩,
   ⟨4, .move .right 1 .right⟩, ⟨5, .rebind .right (some false)⟩]

structure SelectionView where
  byte : Nat
  text : String
  block : Option Code
  issues : List (Nat × Problem)
  deriving Repr, DecidableEq

structure Reading where
  revision : Nat
  reply : Reply
  mark : Mark
  view : Option SelectionView
  deriving Repr, DecidableEq

def summary (d : Document) (a : Address) (qs : List Patch) : Reading :=
  let (rev, reply, p, f) := answerAt d a qs
  ⟨rev, reply, p, f.map fun x => ⟨x.byte, x.row.line.text, x.row.block, x.issues⟩⟩

def keep : List Patch := [⟨0, .amend .left 0 []⟩, ⟨1, .amend .left 0 []⟩]
def replaceFirst : List Patch := [⟨0, .delete .left 0⟩, ⟨1, .insert .left upper⟩]
def pair := sheet [upper, upper] []
def firstRow : Address := (.left, 0)

-- The comment on the first x moves the second by two UTF-8 bytes.
-- Neither the stale move nor the invalid index consumes a revision.
example : summary twins second [] =
      ⟨0, .accepted, some second, some ⟨4, "x", none, [(4, .unbound)]⟩⟩ ∧
    summary twins second (trip.take 2) =
      ⟨1, .stale, some second, some ⟨6, "x", none, [(6, .unbound)]⟩⟩ ∧
    summary twins second (trip.take 3) =
      ⟨1, .missing, some second, some ⟨6, "x", none, [(6, .unbound)]⟩⟩ := by decide

-- The user retries on revision 1. A fresh resolution clears the issue.
example : summary twins second (trip.take 4) =
      ⟨2, .accepted, some (.right, 0), some ⟨8, "x", some (.literal true), []⟩⟩ ∧
    summary twins second (trip.take 5) =
      ⟨3, .accepted, some (.right, 0), some ⟨8, "x", none, [(8, .unbound)]⟩⟩ ∧
    summary twins second (trip.take 7) =
      ⟨5, .accepted, some (.right, 1), some ⟨10, "x!", none, [(10, .unbound)]⟩⟩ ∧
    summary twins second trip =
      ⟨6, .accepted, some (.right, 1), some ⟨10, "x!", some (.literal false), []⟩⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  unfold summary
  rw [answerAt_eq]
  decide

-- Every move targets the same single original. A deferred function
-- of the side would recursively duplicate earlier label lookups.
def repeats (n : Nat) : List Patch :=
  (List.range n).map fun i => ⟨i, .move .left 0 .left⟩

example :
    let d := sheet [upper] []
    let qs := repeats 8
    scan (labelled d qs).2 (.original firstRow) = some firstRow ∧
    (watch d firstRow qs).2 = some firstRow := by
  intro d qs
  rw [(watch_matches d firstRow qs).tracks.scan]
  decide +revert

example : scan (labelled twins trip).2 (.original second) = some (.right, 1) ∧
    scan (labelled pair replaceFirst).2 (.original firstRow) = none ∧
    scan (labelled pair replaceFirst).2 (.added 1) = some firstRow ∧
    (watch pair second replaceFirst).2 = some second ∧
    (watch pair (.left, 2) [⟨0, .insert .left upper⟩]).2 = none := by decide

-- Even the complete final source session and compiler output together
-- cannot recover this fixed initial selection without historical evidence.
theorem no_recovery :
    ¬ ∃ f : Document → Output → Mark, ∀ qs : List Patch,
      f (edit pair qs) (rebuild (edit pair qs)) = (watch pair firstRow qs).2 := by
  rintro ⟨f, h⟩
  have same : edit pair keep = edit pair replaceFirst := by decide
  have he := h keep
  rw [same, h] at he
  exact (by decide : (watch pair firstRow replaceFirst).2 ≠ (watch pair firstRow keep).2) he

example : (query (replay pair keep) 2).answer =
      (query (replay pair replaceFirst) 2).answer ∧
    (watch pair firstRow keep).2 = some firstRow ∧
    summary pair firstRow replaceFirst = ⟨2, .accepted, none, none⟩ := by decide

example : (accepted comment twins trip).length = 6 ∧
    (accepted comment twins trip).foldl transport (some second) = (watch twins second trip).2 :=
  ⟨by decide, (Incremental.Selection.start (m := layout) cache twins second).replay cache_laws trip⟩

def skew := watch (sheet [] [upper]) (.right, 0) (inserts 8)

example : skew.2 = some (.right, 8) ∧
    (inspectRow skew.1 (.right, 8)).visits = 9 ∧
    (inspectRow skew.1.repack (.right, 8)).visits = 2 ∧
    (focus skew.1 skew.2).map Focus.byte = some 20 ∧
    focus skew.1.repack skew.2 = focus skew.1 skew.2 :=
  ⟨by decide, by decide, by decide, by decide, focus_repack ..⟩

end StyleRepair.Linked.Cursor
