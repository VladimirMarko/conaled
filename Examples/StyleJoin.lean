import Applications.Incremental.WeightSplit
import Applications.Incremental.WeightBuild
import Examples.StyleReparse

/-! The same LF window and edit protocol, using local weighted joins. -/
namespace StyleRepair.TextEdit.Window.Local
open Incremental.Cursor Incremental.Splice Weight

structure Edge where
  cut : Cut
  left : Balanced measure cut.left.val
  right : Balanced measure cut.right.val
  calls : Nat

def edge (f : File) (h : Balanced measure f.body.val) (k : Nat) : Edge :=
  let head := record (Linked.header f.scope)
  if k < 2 then ⟨⟨[],.nil,head.take k,head.drop k,f.body,0,0⟩,.empty,h,0⟩
  else if ok : k - 2 < f.body.val.info.width then
    let p := divide h (k-2) ok
    let b := record p.val.item.text
    let a := p.property.1
    ⟨⟨head,⟨_,a.left.valid⟩,b.take p.val.offset,b.drop p.val.offset,
      ⟨_,a.right.valid⟩,p.val.visits,p.val.copies⟩,a.left,a.right,p.val.calls⟩
  else ⟨⟨head,f.body,[],[],.nil,0,0⟩,h,.empty,0⟩

def view (c : Cut) := (c.head,c.left.rows,c.before,c.after,c.right.rows)

theorem edge_eq (f : File) (h : Balanced measure f.body.val) (k : Nat) :
    view (edge f h k).cut = view (splitAtByte f k) := by
  unfold edge splitAtByte
  dsimp only
  split
  · rfl
  split
  · rename_i ok
    have eq := divide_view h (k-2) ok
    simp only [Tree.Split.view, Prod.mk.injEq] at eq
    simp only [view, Index.rows, eq.1, eq.2.1, eq.2.2.1, eq.2.2.2]
  · rfl

structure Packed where
  file : File
  balanced : Balanced measure file.body.val

def combine (a b : Edge) (d : Source) : Packed :=
  let p := join_spec a.left (build_spec measure d.rows).1
  let q := join_spec p.balanced b.right
  ⟨⟨d.scope,⟨_,q.balanced.valid⟩⟩,q.balanced⟩

theorem combine_eq (a b : Edge) (d : Source) :
    (combine a b d).file.source = (assemble a.cut b.cut d).source := by
  have p := join_spec a.left (build_spec measure d.rows).1
  have q := join_spec p.balanced b.right
  simp [File.source, assemble]
  simp [combine, Index.rows, q.rows, p.rows, (build_spec measure d.rows).2.1]

def extract (a b : Cut) (paste : Bytes) :=
  if firstByte a.after && firstByte b.after && (decode paste).isSome then
    recognize (fragment a b paste)
  else none

def parse (f : File) (h : Balanced measure f.body.val) (e : Edit UInt8) :=
  if e.start + e.count ≤ f.size then
    let a := edge f h e.start
    let b := edge f h (e.start + e.count)
    (extract a.cut b.cut e.insert).map (combine a b)
  else none

private theorem across {a b : Edge} {x y : Cut} (paste : Bytes)
    (l : view a.cut = view x) (r : view b.cut = view y) :
    ((extract a.cut b.cut paste).map (combine a b)).map (fun t => t.file.source) =
      (localParse x y paste).map File.source := by
  simp only [view, Prod.mk.injEq] at l r
  simp only [extract, localParse, fragment, l.1, l.2.2.1, l.2.2.2.1, r.2.2.2.1]
  split
  · simp only [Option.map_map, Function.comp_def, combine_eq]
    simp [File.source, assemble, l.2.1, r.2.2.2.2]
  · rfl

theorem parse_eq (f : File) (h : Balanced measure f.body.val) (e : Edit UInt8) :
    (parse f h e).map (fun t => t.file.source) = (reparse f e).map File.source := by
  unfold parse reparse
  split
  · exact across _ (edge_eq ..) (edge_eq ..)
  · rfl

structure State where
  buffer : Buffer
  balanced : Balanced measure buffer.file.body.val

def load (d : Source) (k : Nat) : State :=
  let h := (build_spec measure d.rows).1
  let f := File.mk d.scope ⟨_,h.valid⟩
  ⟨⟨0,f,(some k).filter (allows f),.accepted⟩,h⟩

theorem load_eq (d : Source) (k : Nat) : (load d k).buffer.editor = start d k := by
  simp [load, Buffer.editor, allows_eq, File.source, Index.rows,
    (build_spec measure d.rows).2.1, start]

section
variable (run : (f : File) → Balanced measure f.body.val → Edit UInt8 → Option Packed)

def stepWith (s : State) (p : Patch) : State :=
  let b := s.buffer
  if b.revision ≠ p.revision then ⟨{b with status := .stale},s.balanced⟩
  else match run b.file s.balanced p.edit with
  | none => ⟨{b with status := .malformed},s.balanced⟩
  | some t =>
    ⟨⟨b.revision+1,t.file,(p.edit.move b.selected).filter (allows t.file),.accepted⟩,t.balanced⟩

variable (agrees : ∀ f h e, (run f h e).map (fun t => t.file.source) =
    (reparse f e).map File.source)
include agrees

theorem stepWith_eq (s : State) (p : Patch) :
    (stepWith run s p).buffer.editor = (update s.buffer p).editor := by
  have eq := agrees s.buffer.file s.balanced p.edit
  simp only [stepWith, update, updateWith]
  split
  · rfl
  cases hp : run s.buffer.file s.balanced p.edit <;>
    cases hr : reparse s.buffer.file p.edit <;>
    simp [hp,hr] at eq <;> simp [Buffer.editor, allows_eq, eq]

theorem history_of_parse {s : State} {r : Raw} (h : Matches s.buffer.editor r) (ps : List Patch) :
    (ps.foldl (stepWith run) s).buffer.editor = ps.foldl applyPatch s.buffer.editor := by
  induction ps generalizing s r with
  | nil => rfl
  | cons p ps ih =>
    have eq := (stepWith_eq run agrees s p).trans (update_eq _ (canonical.mp h.parsed).2 p)
    have next := h.next p
    rw [← eq] at next
    rw [List.foldl_cons, List.foldl_cons, ih next, eq]

theorem correct_of_parse {bs : Bytes} {d : Source} (h : recognize bs = some d)
    (k : Nat) (ps : List Patch) :
    let s := (ps.foldl (stepWith run) (load d k)).buffer
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.editor r ∧ s.file.source.encode = r.data ∧ focused s = reference r := by
  intro s r
  have init := initial h k
  rw [← load_eq] at init
  have rel : Matches s.editor r := by
    unfold s
    rw [history_of_parse run agrees init]
    exact init.history ps
  refine ⟨rel, encode_recognize rel.parsed, ?_⟩
  rw [← rel.answer_eq]
  simp [focused, answer, Buffer.editor, funext (read_eq s.file)]

end

def step := stepWith parse

theorem step_eq (s : State) (p : Patch) :
    (step s p).buffer.editor = (update s.buffer p).editor :=
  stepWith_eq parse parse_eq s p

theorem history {s : State} {r : Raw} (h : Matches s.buffer.editor r) (ps : List Patch) :
    (ps.foldl step s).buffer.editor = ps.foldl applyPatch s.buffer.editor :=
  history_of_parse parse parse_eq h ps

theorem correct {bs : Bytes} {d : Source} (h : recognize bs = some d)
    (k : Nat) (ps : List Patch) :
    let s := (ps.foldl step (load d k)).buffer
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.editor r ∧ s.file.source.encode = r.data ∧ focused s = reference r :=
  correct_of_parse parse parse_eq h k ps

end StyleRepair.TextEdit.Window.Local
