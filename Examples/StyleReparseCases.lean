import Examples.StyleReparse
import Examples.StyleTextEditCases

namespace StyleRepair.TextEdit.Window
open Incremental.Cursor Linked.Cursor

def run (ps : List Patch) := ps.foldl update (loadSource pair 4)

example (ps : List Patch) :
    (run ps).editor = watch ps ∧ focused (run ps) = reference (oracle ps) := by
  have h := initial parsed 4
  rw [← load_eq] at h
  exact ⟨(history h ps).trans (by rw [load_eq]; rfl), (correct parsed 4 ps).2.2⟩

-- The inserted x starts the row. Ending the fragment just before the old
-- x gives the wrong verdict and would preserve a retired selection.
example : recognize (bytes "-\nx") = none ∧
    (run [change 0 4 0 "x"]).file.source.encode = bytes "-\nx\nxx\n" ∧
    (run [change 0 4 0 "x"]).selected = none := by decide

-- A split exposes a bad opcode inside a previously accepted comment.
def question := change 0 3 0 "?"
example : (run [question, splitRows]).editor =
    { (run [question]).editor with status := .malformed } ∧
    (run [question, change 1 3 1 "\nx"]).selected = some 6 ∧
    (run [joinRows, splitRows]).selected = none ∧
    (run [change 0 5 1 ""]).status = .malformed := by decide

-- Cuts at the same interior byte leave valid output, yet must fail.
def middle := change 1 4 0 ""
example : (run [accent, middle]).editor = { (run [accent]).editor with status := .malformed } ∧
    (run [accent, cut]).status = .malformed ∧
    (run [accent, change 1 4 1 ""]).status = .malformed ∧
    (run [accent, bad, change 1 6 1 "S"]).selected = none ∧
    (run (retry.take 5)).status = .stale ∧
    focused (run retry) = some ⟨5, ⟨useX, some (.literal true)⟩, []⟩ := by decide

def bindFalse := change 0 0 2 "0\n"
def flipHeader := change 1 0 1 "1"
example : focused (run [bindFalse]) = some ⟨4, ⟨useX, some (.literal false)⟩, []⟩ ∧
    focused (run [bindFalse, flipHeader]) = some ⟨4, ⟨useX, some (.literal true)⟩, []⟩ ∧
    (run [duplicate]).selected = some 6 ∧ (run [appendUse]).selected = some 4 ∧
    (run [replace]).selected = none ∧ (run [change 0 7 0 ""]).status = .malformed := by decide

/-- Logical costs for a request, excluding the subsequent focused read.
The linear comparison counts a full source render, recognition and role scan. -/
structure Work where
  paths : Nat := 0
  copies : Nat := 0
  endpoints : Nat := 0
  localBytes : Nat := 0
  newRows : Nat := 0
  role : Nat := 0
  oldBytes : Nat := 0
  fullBytes : Nat := 0
  linearRole : Nat := 0
  deriving Repr, DecidableEq

def work (s : Buffer) (p : Patch) : Work := Id.run do
  if s.revision ≠ p.revision then return {}
  let e := p.edit
  let n := s.file.size
  if n < e.start + e.count then return {oldBytes := n}
  let a := splitAtByte s.file e.start
  let b := splitAtByte s.file (e.start + e.count)
  let w : Work := {
    paths := a.visits + b.visits
    copies := a.copies + b.copies
    endpoints := a.before.length + a.after.length + b.before.length + b.after.length
    oldBytes := n }
  if !(firstByte a.after && firstByte b.after && (decode e.insert).isSome) then return w
  let raw := fragment a b e.insert
  let payload := {w with localBytes := raw.length, fullBytes := n - e.count + e.insert.length}
  let some d := recognize raw | return payload
  let f := assemble a b d
  let made := {payload with newRows := d.rows.length}
  let some k := e.move s.selected | return made
  return {made with role := (search f k).2, linearRole := (probe k 2 f.body.rows).2}

structure ReadWork where
  rows : Nat
  nodes : Nat
  height : Nat
  visits : Nat
  linear : Nat
  rebuiltPath : Nat
  deriving DecidableEq, Repr

/-- Compare a live read with a linear ordinal search and fresh tree lookup.
Includes the retained shape of the incremental tree even on a lost mark. -/
def readWork (s : Buffer) : ReadWork :=
  let t := s.file.body.val
  let size := ReadWork.mk t.info.count t.nodes t.height
  match s.selected with
  | none => size 0 0 0
  | some k =>
    let q := probe k 2 s.file.body.rows
    let path := q.1.map fun i => (inspectRow (openFile s.file.source.doc) (.left,i)).visits
    size (search s.file k).2 q.2 (path.getD 0)

def many : Source := ⟨none, List.replicate 64 useX⟩
def large := loadSource many 128
def eraseBody := change 0 3 126 ""
def paste := change 0 2 0 (String.join (List.replicate 64 "x\n"))
def skew := (List.range 64).foldl (fun s i => update s (change i 2 0 "x\n")) (run [])
def huge : Line := ⟨.named, List.replicate 1024 'a'⟩
def big (ls : List Line) := loadSource ⟨none,ls⟩ 2

example : work (run [accent]) middle = ⟨4,0,8,0,0,0,8,0,0⟩ ∧
    work (run [accent]) bad = ⟨4,0,4,4,0,0,8,8,0⟩ ∧
    work (run [accent]) replace = {} ∧ work (run []) (change 0 7 0 "") = {oldBytes := 6} :=
  by decide

theorem many_parsed : recognize many.encode = some many := by
  refine canonical.mpr ⟨rfl, ?_⟩
  intro l hl
  have eq : l = useX := (List.mem_replicate.mp hl).2
  rw [eq]
  decide

example : focused (update large accent) = some ⟨130, ⟨useX, none⟩, [(130, .unbound)]⟩ ∧
    focused (update (update large accent) flipHeader) =
      some ⟨130, ⟨useX, some (.literal true)⟩, []⟩ := by decide

example : work large accent = ⟨14,10,4,6,1,8,130,132,64⟩ ∧
    work (update large accent) flipHeader = ⟨0,0,4,2,0,8,132,132,64⟩ ∧
    work large eraseBody = ⟨14,10,4,4,1,0,130,4,0⟩ := by decide

example : (repack skew).editor = skew.editor := repack_eq _

end StyleRepair.TextEdit.Window
