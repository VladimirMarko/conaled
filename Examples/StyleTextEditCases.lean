import Examples.StyleTextEdit

namespace StyleRepair.TextEdit
open Linked Linked.Cursor Incremental.Splice

def useX : Line := ⟨.named, []⟩
def pair : Source := ⟨none,[useX,useX]⟩
def input := bytes "-\nx\nx\n"

theorem parsed : recognize input = some pair := by decide

example : ordinal 4 2 pair.rows = some 1 := ordinal_start pair.scope pair.rows 2 1 (by decide)

def watch (ps : List Patch) := ps.foldl applyPatch (start pair 4)
def oracle (ps : List Patch) := ps.foldl applyRaw (tag input pair 4)

theorem compare (ps : List Patch) : Matches (watch ps) (oracle ps) :=
  (initial parsed 4).history ps

def change (rev offset count : Nat) (s : String) : Patch :=
  ⟨rev, ⟨offset, count, bytes s⟩⟩

def duplicate := change 0 4 0 "x\n"
def appendUse := change 0 6 0 "x\n"
def replace := change 0 4 1 "x"
def joinRows := change 0 3 1 ""
def splitRows := change 1 3 0 "\n"

-- Both insertions produce exactly the same parsed source. The stale
-- warning at byte 4 coincides with a new one after the first insertion.
example : (watch [duplicate]).selected = some 6 ∧
    (watch [appendUse]).selected = some 4 ∧
    readAt (watch [duplicate]).source 4 = answer (watch []) ∧
    (answer (watch [duplicate])).map Focus.issues = some [(6, .unbound)] := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · exact (selected_iff (s := start pair 4) (i := 4) (p := duplicate)
      (by decide) (by decide) 6).mpr (by decide)
  rw [(compare [duplicate]).answer_eq]
  decide

-- The initial file and chosen address are fixed. Even the full final
-- parse, revision, status and diagnostics cannot identify the original.
theorem no_inference :
    ¬ ∃ f : Source → Nat → Status → Output → Option Nat, ∀ ps,
      let s := watch ps
      f s.source s.revision s.status (rebuild s.source.doc) = s.selected := by
  rintro ⟨f,h⟩
  have left := h [duplicate]
  have right := h [appendUse]
  dsimp only at left right
  have same : (watch [duplicate]).source = (watch [appendUse]).source := by decide
  rw [same] at left
  exact (by decide : (watch [duplicate]).selected ≠ (watch [appendUse]).selected)
    (left.symm.trans right)

example : (watch [replace]).source = pair ∧ (watch [replace]).selected = none ∧
    (watch [joinRows]).source = ⟨none, [⟨.named, ['x']⟩]⟩ ∧
    (watch [joinRows, splitRows]).source = pair ∧
    (watch [joinRows, splitRows]).selected = none :=
  ⟨by decide, by decide, by decide, by decide,
    lost (watch [joinRows]) (by decide) [splitRows]⟩

-- The other mark survives the same join and split, because the
-- first opcode remains at the start throughout.
example :
    let ps := [joinRows, splitRows]
    let s := ps.foldl applyPatch (start pair 2)
    (answer s).isSome ∧ s.selected = some 2 := by
  intro ps s
  rw [show (answer s).isSome = s.selected.isSome from ((initial parsed 2).history ps).available]
  decide +revert

-- The first comment adds two bytes. Even an identical byte replacement
-- is malformed when it cuts through the middle of é.
def accent := change 0 3 0 "é"
def cut : Patch := ⟨1, ⟨3, 1, [195]⟩⟩
def bad := change 1 6 1 "?"
def correction := change 1 3 2 "."
def bindX := change 2 0 1 "1"
def retry := [accent, cut, bad, correction, replace, bindX]

example : (watch [accent]).source.encode = bytes "-\nxé\nx\n" ∧
    (watch [accent]).selected = some 6 ∧
    splice (watch [accent]).source.encode cut.edit = (watch [accent]).source.encode ∧
    (watch [accent, cut]) = { watch [accent] with status := .malformed } ∧
    (watch [accent, cut, bad]) = watch [accent, cut] ∧
    (watch (retry.take 5)).status = .stale ∧
    (watch retry).revision = 3 ∧ (watch retry).selected = some 5 := by decide

-- Correct the malformed opcode at the same revision and range.
-- The fresh S reports a spelling issue, but it is a different occurrence.
example :
    let ps := [accent, bad, change 1 6 1 "S"]
    (watch ps).status = .accepted ∧ (watch ps).selected = none ∧
    (rebuild (watch ps).source.doc).issues = [(2, .unbound), (6, .oldSpelling)] := by decide

example : answer (watch retry) = some ⟨5, ⟨useX, some (.literal true)⟩, []⟩ ∧
    (watch retry).source.encode[5]? = input[4]? := by
  constructor
  · rw [(compare retry).answer_eq]
    decide
  · exact original_byte (s := start pair 4) (i := 4) (by decide) retry (by decide)

example : (start pair 3).selected = none ∧
    (watch [change 0 7 0 "x\n"]).status = .malformed ∧
    (watch [change 0 5 1 ""]).status = .malformed ∧
    (watch [⟨0, ⟨3,0,[255]⟩⟩]).status = .malformed := by decide

-- Prepending sixteen records puts the original at ordinal 17.
def longEdit := change 0 2 0 (String.join (List.replicate 16 "x\n"))

example :
    let s := watch [longEdit]
    s.selected = some 36 ∧ (oracle [longEdit]).marks.length = 38 ∧
    probe 36 2 s.source.rows = (some 17,18) ∧
    (inspectRow (openFile s.source.doc) (.left,17)).visits = 3 := by
  intro s
  rw [probe_eq]
  decide +revert

end StyleRepair.TextEdit
