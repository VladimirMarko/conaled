import Examples.StyleDiagnosticPath

namespace StyleRepair.TextEdit.Window.Diagnostic
open Incremental.Cursor Weight Local Direct

structure Session where
  state : State
  indexes : Both state.buffer.file

def loadCache (b : Bool) (d : Source) (k : Nat) :
    Cache b (Local.load d k).buffer.file :=
  ⟨_,(build_spec (layout b) d.rows).1,
    (build_spec _ _).2.1.trans (build_spec measure d.rows).2.1.symm⟩

def start (d : Source) (k : Nat) : Session :=
  ⟨Local.load d k,loadCache false d k,loadCache true d k⟩

def insert (b : Bool) (z : Route) (xs : List Line) :=
  grouped z.path (build (layout b) xs)

theorem Valid.insert {b : Bool} {xs ys : List Line} {r : Route} {h : Nat}
    (v : Valid b xs ys h r) (ls : List Line) :
    Replaced (layout b) r.path groupLimit (xs ++ ls ++ ys) (Diagnostic.insert b r ls) := by
  have eq := v.fits.grouped v.light (build_spec (layout b) ls).1
  rwa [(build_spec (layout b) ls).2.1] at eq

variable {f g : File} {b : Bool}

/-- Only the two byte positions and the accepted rows are needed.
The source tree supplies the cuts in the specification. -/
def Cache.install (c : Cache b f) (h : Balanced measure f.body.val)
    (i j : Nat) (le : i ≤ j) (ls : List Line)
    (rows : g.body.rows = (edge f h i).cut.left.rows ++ ls ++ (edge f h j).cut.right.rows) :
    Cache b g :=
  let z := route h c i j le
  let ok := z.property.insert ls
  ⟨_,ok.balanced,ok.items.trans rows.symm⟩

def reject (s : Session) (status : Status) : Session :=
  ⟨⟨{s.state.buffer with status},s.state.balanced⟩,s.indexes⟩

/-- Run the same recognition and adaptive source installation once.
Only a successful recognition reaches the additional paths. -/
def step (s : Session) (p : Patch) : Session :=
  let old := s.state.buffer
  let f := old.file
  let e := p.edit
  if old.revision ≠ p.revision then reject s .stale
  else if e.start + e.count ≤ f.size then
    let x := Direct.plan f s.state.balanced e.start (e.start+e.count) (Nat.le_add_right ..)
    match x.val.extract e.insert with
    | none => reject s .malformed
    | some d =>
      let t := x.property.installWith Group.adaptive d
      have rows := (Group.adaptive.spec x.property d.rows).items
      let applyTo := fun {b} (c : Cache b f) =>
        c.install (g := t.file) s.state.balanced e.start (e.start+e.count)
          (Nat.le_add_right ..) d.rows rows
      ⟨⟨⟨old.revision+1,t.file,(e.move old.selected).filter (allows t.file),.accepted⟩,
        t.balanced⟩,applyTo s.indexes.absent,applyTo s.indexes.present⟩
  else reject s .malformed

theorem step_eq (s : Session) (p : Patch) :
    (step s p).state = Group.adaptive.step s.state p := by
  simp only [step,Method.step,stepWith,Method.parse]
  split
  · rfl
  split
  · split <;> rename_i hit <;> rw [hit] <;> rfl
  · rfl

theorem history (s : Session) (ps : List Patch) :
    (ps.foldl step s).state = ps.foldl Group.adaptive.step s.state := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => rw [List.foldl_cons,ih,step_eq,List.foldl_cons]

def next (r : Raw) (cursor : Nat) :=
  (recognize r.data).bind fun d => first cursor (Linked.rebuild d.doc).issues

theorem correct {bs : Bytes} {d : Source} (ok : recognize bs = some d)
    (k : Nat) (ps : List Patch) (cursor : Nat) :
    let s := ps.foldl step (start d k)
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.state.buffer.editor r ∧ s.state.buffer.file.source.encode = r.data ∧
    focused s.state.buffer = reference r ∧
    (s.indexes.query cursor).answer = next r cursor ∧
    (s.indexes.query cursor).visits ≤ rank (rows s.state) + 1 := by
  intro s r
  have eq := Group.adaptive.correct ok k ps
  have h : s.state = ps.foldl Group.adaptive.step (Local.load d k) := history _ _
  dsimp only at eq
  rw [← h] at eq
  have q := s.indexes.correct cursor
  refine ⟨eq.1,eq.2.1,eq.2.2,?_,q.2⟩
  unfold next r
  rw [eq.1.parsed]
  exact q.1

end StyleRepair.TextEdit.Window.Diagnostic
