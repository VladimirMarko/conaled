import Examples.StyleWindow

namespace StyleRepair.TextEdit.Window
open Incremental.Cursor Linked Linked.Cursor

def search (f : File) (k : Nat) : Option Line × Nat :=
  if 2 ≤ k ∧ k < f.size then
    match f.body.val.covering (k - 2) with
    | some (l, i, n) => (if i = 0 then some l else none, n)
    | none => (none, 0)
  else (none, 0)

private theorem ordinal_before (xs : List Line) (k b : Nat) (h : k < b) :
    ordinal k b xs = none := by
  induction xs generalizing b with
  | nil => rfl
  | cons l ls ih =>
    rw [ordinal, ite_eq_right (by omega), ih _ (by omega)]
    rfl

private theorem ordinal_cover (ls rs : List Line) (l : Line) (i : Nat)
    (hi : i < measure.width l) (b k : Nat) (eq : k = b + extent measure ls + i) :
    ordinal k b (ls ++ l :: rs) = if i = 0 then some ls.length else none := by
  induction ls generalizing b with
  | nil =>
    simp only [extent, Nat.add_zero] at eq
    simp only [List.nil_append, ordinal, List.length_nil]
    change i < l.text.utf8ByteSize + 1 at hi
    split
    · rw [ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ordinal_before _ _ _ (by omega)]
      rfl
  | cons x xs ih =>
    rw [extent] at eq
    change k = b + (x.text.utf8ByteSize + 1 + extent measure xs) + i at eq
    rw [List.cons_append, ordinal, ite_eq_right (by omega), ih _ (by omega)]
    split <;> rfl

theorem search_eq (f : File) (k : Nat) :
    (search f k).1 = (ordinal k 2 f.body.rows).bind (f.body.rows[·]?) ∧
    (search f k).2 ≤ f.body.val.height := by
  unfold search
  split
  · rename_i valid
    unfold File.size at valid
    obtain ⟨p,hp,spec⟩ := f.body.property.partition (k-2) (by omega)
    rw [Tree.covering_eq, hp]
    have pos := spec.position
    have eq : f.body.rows = p.left.items ++ p.item :: p.right.items := spec.rows
    rw [eq, ordinal_cover _ _ _ _ spec.inside _ _ (by omega)]
    refine ⟨?_,spec.cost⟩
    simp only [Option.map_some]
    split
    · simp
    · rfl
  · rename_i no
    refine ⟨?_,Nat.zero_le _⟩
    cases ho : ordinal k 2 f.body.rows with
    | none => rfl
    | some i =>
      have low := (ordinal_eq f.scope ho).2.1
      have high := Source.in_bounds (d := f.source)
        (show (ordinal k 2 f.body.rows).isSome by rw [ho]; rfl)
      rw [← f.size_eq] at high
      omega

def inspect (e : Binding) (k : Nat) (l : Line) : Focus :=
  let x := build e l
  ⟨k,x,(layout.events x).map (k, ·)⟩

def read (f : File) (k : Nat) := (search f k).1.map (inspect f.scope k)

theorem read_eq (f : File) (k : Nat) : read f k = readAt f.source k := by
  rw [read, (search_eq f k).1, readAt]
  let t := (openFile f.source.doc).file.left.index
  have rows : t.val.items = f.body.rows.map (build f.scope) := by
    change t.rows = _
    exact Index.rows_build _
  change _ = Linked.Cursor.focus (openFile f.source.doc)
    ((ordinal k 2 f.body.rows).map (Incremental.Linked.Side.left, ·))
  cases ho : ordinal k 2 f.body.rows with
  | none => rfl
  | some i =>
    have pos := (ordinal_eq f.scope ho).2.1
    change _ = (t.val.locate 2 i).answer.bind (fun (j,x) =>
      some (Focus.mk j x ((layout.events x).map (j, ·))))
    rw [t.property.locate_eq, rows, pos, List.getElem?_map]
    rw [Option.bind_some]
    cases f.body.rows[i]? <;> rfl

def allows (f : File) (k : Nat) := (search f k).1.isSome

theorem allows_eq (f : File) : allows f = f.source.allowed := by
  funext k
  rw [← readAt_live, ← read_eq]
  simp [allows, read]

structure Buffer where
  revision : Nat
  file : File
  selected : Option Nat
  status : Status

def Buffer.editor (s : Buffer) : TextEdit.Editor :=
  ⟨s.revision, s.file.source, s.selected, s.status⟩

def loadSource (d : Source) (k : Nat) : Buffer :=
  let f := File.mk d.scope (.build d.rows)
  ⟨0, f, (some k).filter (allows f), .accepted⟩

def updateWith (joinRows : Cut → Cut → Source → File) (s : Buffer) (p : TextEdit.Patch) :
    Buffer :=
  if s.revision ≠ p.revision then {s with status := .stale}
  else
    match reparse s.file p.edit joinRows with
    | none => {s with status := .malformed}
    | some f => ⟨s.revision + 1, f, (p.edit.move s.selected).filter (allows f), .accepted⟩

def update (s : Buffer) (p : TextEdit.Patch) := updateWith assemble s p

def focused (s : Buffer) := s.selected.bind (read s.file)

theorem load_eq (d : Source) (k : Nat) : (loadSource d k).editor = start d k := by
  simp [Buffer.editor, loadSource, allows_eq, File.source, start]

theorem update_eq (s : Buffer) (ok : Clean s.file.body.rows) (p : TextEdit.Patch) :
    (update s p).editor = applyPatch s.editor p := by
  have eq := reparse_eq ok p.edit (f := s.file)
  unfold Buffer.editor
  simp only [update, updateWith, applyPatch]
  by_cases stale : s.revision ≠ p.revision
  · rw [ite_eq_left stale, ite_eq_left stale]
  rw [ite_eq_right stale, ite_eq_right stale]
  by_cases good : cuts s.file.source.encode p.edit
  · rw [ite_eq_left good] at eq ⊢
    rw [← eq]
    cases reparse s.file p.edit <;> simp [allows_eq]
  · rw [ite_eq_right good] at eq ⊢
    rw [Option.map_eq_none_iff.mp eq]

section
variable (step : Buffer → TextEdit.Patch → Buffer)
  (same : ∀ s p, (step s p).editor = (update s p).editor)
include same

theorem history_of_update {s : Buffer} {r : Raw} (h : Matches s.editor r) (ps : List TextEdit.Patch) :
    (ps.foldl step s).editor = ps.foldl applyPatch s.editor := by
  induction ps generalizing s r with
  | nil => rfl
  | cons p ps ih =>
    have eq := (same s p).trans (update_eq s (canonical.mp h.parsed).2 p)
    have next := h.next p
    rw [← eq] at next
    rw [List.foldl_cons, List.foldl_cons, ih next, eq]

/-- The same revisions, replies, exact bytes, original marks and focused
results as raw byte replacement followed by full parsing and rebuilding. -/
theorem correct_of_update {bs : Bytes} {d : Source} (h : recognize bs = some d)
    (k : Nat) (ps : List TextEdit.Patch) :
    let s := ps.foldl step (loadSource d k)
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.editor r ∧ s.file.source.encode = r.data ∧ focused s = reference r := by
  intro s r
  have init := initial h k
  rw [← load_eq] at init
  have rel : Matches s.editor r := by
    unfold s
    rw [history_of_update step same init]
    exact init.history ps
  refine ⟨rel, encode_recognize rel.parsed, ?_⟩
  rw [← rel.answer_eq]
  simp [focused, answer, Buffer.editor, funext (read_eq s.file)]

end

theorem history {s : Buffer} {r : Raw} (h : Matches s.editor r) (ps : List TextEdit.Patch) :
    (ps.foldl update s).editor = ps.foldl applyPatch s.editor :=
  history_of_update update (fun _ _ => rfl) h ps

/-- The same revisions, replies, exact bytes, original marks and focused
results as raw byte replacement followed by full parsing and rebuilding. -/
theorem correct {bs : Bytes} {d : Source} (h : recognize bs = some d)
    (k : Nat) (ps : List TextEdit.Patch) :
    let s := ps.foldl update (loadSource d k)
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.editor r ∧ s.file.source.encode = r.data ∧ focused s = reference r :=
  correct_of_update update (fun _ _ => rfl) h k ps

def repack (s : Buffer) : Buffer :=
  {s with file := {s.file with body := s.file.body.repack}}

theorem repack_eq (s : Buffer) : (repack s).editor = s.editor := by
  simp [Buffer.editor, File.source, repack]

end StyleRepair.TextEdit.Window
