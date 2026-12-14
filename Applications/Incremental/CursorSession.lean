import Applications.Incremental.Linked
import Applications.Incremental.CursorEdits

/-! A measured representation of the two regions in a linked session.
Flattening commutes with the cached adapter's existing transition. -/
namespace Incremental.Cursor
open Linked

variable {E A B D P : Type} {m : Layout B P}

def transform (f : B → B) : Tree B P → Index m
  | .empty => .nil
  | .leaf a _ _ => .one (f a)
  | .node _ l r => (transform f l).append (transform f r)

@[simp] theorem rows_transform (f : B → B) (t : Tree B P) :
    (transform (m := m) f t).rows = t.items.map f := by
  induction t <;> simp_all [transform, Tree.items]

structure Part (E : Type) (m : Layout B P) where
  context : E
  index : Index m

structure File (E : Type) (m : Layout B P) where
  left : Part E m
  right : Part E m

structure State (E : Type) (m : Layout B P) where
  revision : Nat
  file : File E m
  reply : Reply

def Part.region (p : Part E m) : Region E B := ⟨p.context, p.index.rows⟩
def File.page (p : File E m) : Page E B := ⟨p.left.region, p.right.region⟩
def State.session (s : State E m) : Session E B := ⟨s.revision, s.file.page, s.reply⟩

def load (m : Layout B P) (s : Session E B) : State E m :=
  let pack (p : Region E B) : Part E m := ⟨p.context, .build p.items⟩
  ⟨s.revision, ⟨pack s.page.left, pack s.page.right⟩, s.reply⟩

@[simp] theorem session_load (s : Session E B) : (load m s).session = s := by
  simp [load, State.session, File.page, Part.region]

def File.get (p : File E m) : Side → Part E m
  | .left => p.left
  | .right => p.right

def File.set (p : File E m) (s : Side) (t : Part E m) : File E m :=
  match s with
  | .left => { p with left := t }
  | .right => { p with right := t }

theorem get_page (p : File E m) (s : Side) : p.page.get s = (p.get s).region := by
  cases s <;> rfl

theorem page_set (p : File E m) (s : Side) (t : Part E m) :
    (p.set s t).page = p.page.set s t.region := by cases s <;> rfl

variable (a : Adapter E A D B)

def push (p : File E m) (s : Side) (x : A) :=
  let t := p.get s
  p.set s { t with index := (Index.one (a.prepare t.context x)).append t.index }

def applyEdit (p : File E m) : Edit E A D → Option (File E m)
  | .insert s x => some (push a p s x)
  | .delete s i =>
    let t := p.get s
    t.index.atIndex i |>.map fun _ => p.set s { t with index := t.index.erase i }
  | .move s i dest =>
    let t := p.get s
    t.index.atIndex i |>.map fun b =>
      push a (p.set s { t with index := t.index.erase i }) dest (a.source b)
  | .amend s i d =>
    let t := p.get s
    t.index.atIndex i |>.map fun b =>
      p.set s { t with index := t.index.update i (a.amend d b) }
  | .rebind s e =>
    let t := p.get s
    some (p.set s ⟨e, transform (fun b => a.prepare e (a.source b)) t.index.val⟩)

theorem page_push (p : File E m) (s : Side) (x : A) :
    (push a p s x).page = prepend a p.page s x := by
  simp [push, prepend, page_set, get_page, Part.region]

theorem page_applyEdit (p : File E m) (e : Edit E A D) :
    (applyEdit a p e).map File.page = attempt a p.page e := by
  cases e <;>
    simp [applyEdit, attempt, get_page, page_push, page_set, Part.region,
      Option.map_map, Function.comp_def]
  rfl

def advance (s : State E m) (q : Request E A D) : State E m :=
  if s.revision = q.revision then
    match applyEdit a s.file q.edit with
    | none => { s with reply := .missing }
    | some p => ⟨s.revision + 1, p, .accepted⟩
  else { s with reply := .stale }

theorem session_advance (s : State E m) (q : Request E A D) :
    (advance a s q).session = step a s.session q := by
  simp only [advance, step, State.session, ← page_applyEdit]
  split
  · cases applyEdit a s.file q.edit <;> rfl
  · rfl

theorem session_history (s : State E m) (qs : List (Request E A D)) :
    (qs.foldl (advance a) s).session = qs.foldl (step a) s.session := by
  induction qs generalizing s with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons, ih, session_advance, List.foldl_cons]

def State.repack (s : State E m) : State E m :=
  let compact (p : Part E m) : Part E m := { p with index := p.index.repack }
  { s with file := ⟨compact s.file.left, compact s.file.right⟩ }

@[simp] theorem State.session_repack (s : State E m) : s.repack.session = s.session := by
  simp [State.repack, State.session, File.page, Part.region]

theorem repack_history (s : State E m) (qs : List (Request E A D)) :
    (qs.foldl (advance a) s.repack).session = (qs.foldl (advance a) s).session := by
  rw [session_history, session_history, State.session_repack]

/-- Logical work of advance, starting from an already prepared file.
The profiler itself can traverse the index. Visits count calls to get,
replace and transform. Joins count attempts, including empty-child pruning. -/
structure Work where
  visits : Nat := 0
  joins : Nat := 0
  widths : Nat := 0
  prepares : Nat := 0
  deriving DecidableEq, Repr

def indexedWork (t : Tree B P) (i newItems prepared : Nat) : Work :=
  let path := t.path i
  if i < t.info.count then
    ⟨2 * path, path - 1 + prepared, newItems, prepared⟩
  else ⟨path, 0, 0, 0⟩

def work (s : State E m) (q : Request E A D) : Work :=
  if s.revision ≠ q.revision then {} else
  let tree (side : Side) := (s.file.get side).index.val
  match q.edit with
  | .insert .. => ⟨0, 1, 1, 1⟩
  | .amend side i _ => indexedWork (tree side) i 1 0
  | .delete side i => indexedWork (tree side) i 0 0
  | .move side i _ => indexedWork (tree side) i 1 1
  | .rebind side _ =>
    let t := tree side
    ⟨t.nodes, t.nodes / 2, t.info.count, t.info.count⟩

end Incremental.Cursor
