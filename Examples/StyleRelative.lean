import Applications.Incremental.GapTable
import Applications.Incremental.SupportEdit
import Applications.Incremental.SupportBalance
import Examples.StyleSurvivors
import Examples.StyleNameWork
import Mathlib.Data.Char
import Mathlib.Order.WithBot

/-! Compare five indexes on the same accepted recognition window.
Keep all five in the experiment so a query can check each version. -/
namespace StyleRepair.TextEdit.Names.Relative
open Incremental.Cursor Incremental.Postings Window Window.Local Window.Direct

open Support (KeyMerge)

/-- Existing filter merge. Replay the membership tests to measure
logical equality comparisons separately from the filtering pass. -/
def control : KeyMerge Key where
  run xs ys := (xs.filter (· ∉ ys) ++ ys, (xs.map fun x => tests (x == ·) ys).sum)
  mem := by
    intro x xs ys
    simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
    grind

def increasing : KeyMerge Key := KeyMerge.sorted (K := WithBot Char)

structure Cache (f : File) where
  directory : Gaps.Directory Key
  shared : Support.Tree Key
  absolute : Table Key
  plain : Support.Overlay.Built Key
  ordered : Support.Overlay.Built Key
  plain_valid : Support.Overlay.Exact control format plain.tree f.body.rows
  ordered_valid : Support.Overlay.Exact increasing format ordered.tree f.body.rows
  gaps_valid : Gaps.Valid format 2 f.body.rows directory
  shared_valid : Support.Valid format shared f.body.rows
  absolute_valid : Exact format 2 f.body.rows absolute

structure Session where
  env : Scope
  source : Local.State
  cache : Cache source.buffer.file

def start (env : Scope) (d : Source) (k : Nat) : Session :=
  let s := Local.load d k
  have rows : s.buffer.file.body.rows = d.rows := (Weight.build_spec measure d.rows).2.1
  let shape := Weight.build Support.Overlay.unitRows d.rows
  ⟨env,s,⟨Gaps.build format d.rows,Support.decorate format s.buffer.file.body.val,
    build format 2 d.rows,Support.Overlay.paint control format shape,
    Support.Overlay.paint increasing format shape,
    by rw [rows]; exact Support.Overlay.Exact.build ..,
    by rw [rows]; exact Support.Overlay.Exact.build ..,
    by rw [rows]; exact Gaps.valid_build ..,
    Support.valid_decorate ..,by rw [rows]; exact Incremental.Postings.exact_build format 2 d.rows⟩⟩

variable {f g : File}

def Cache.install (c : Cache f) (h : Weight.Balanced measure f.body.val)
    {i j : Nat} (le : i ≤ j) (ok : j ≤ f.size) {z : Job}
    (ready : Ready (edge f h i).cut (edge f h j).cut z) (us : List Line)
    (rows : g.body.rows = (edge f h i).cut.left.rows ++ us ++ (edge f h j).cut.right.rows) :
    Cache g :=
  let a := survivors z.path
  let w := f.body.val.info.width
  let lo := a.1.bytes
  let hi := w-a.2.bytes
  let fresh := Support.decorate format (Weight.build measure us)
  let gaps := Gaps.repair format c.directory w lo hi us
  let tree := Support.splice c.shared a.1.rows a.2.rows fresh
  let table := Incremental.Postings.repair format c.absolute (2+lo) (2+hi) us
  have valid : Gaps.Valid format 2 g.body.rows gaps ∧
      Support.Valid format tree g.body.rows ∧ Exact format 2 g.body.rows table := by
    obtain ⟨mid,old⟩ := window h le ok
    have gw := c.gaps_valid
    have sw := c.shared_valid
    have aw := c.absolute_valid
    rw [old] at gw sw aw
    have width : w = format.size f.body.rows := by
      rw [size_eq]; exact h.valid.correct.width
    rw [old] at width
    have freshOk : Support.Valid format fresh us := by
      have e := Support.valid_decorate format (Weight.build measure us)
      rwa [(Weight.build_spec measure us).2.1] at e
    have stop : hi = format.size (edge f h i).cut.left.rows + format.size mid := by
      simp only [hi,a,survivors_eq ready.fits,size,width,Format.size_append]
      omega
    rw [rows,List.append_assoc]
    dsimp only [gaps,tree,table]
    rw [stop,width]
    simp only [lo,a,survivors_eq ready.fits,size,← Nat.add_assoc]
    exact ⟨gw.repair us,sw.splice freshOk,aw.repair us⟩
  have overlay {u : KeyMerge Key} {t : Support.Tree Key}
      (ht : Support.Overlay.Exact u format t f.body.rows) :
      Support.Overlay.Exact u format
        (Support.Overlay.splice u format t a.1.rows a.2.rows us).tree g.body.rows := by
    obtain ⟨mid,old⟩ := window h le ok
    rw [old] at ht
    rw [rows,List.append_assoc]
    simp only [a,survivors_eq ready.fits,size]
    exact ht.splice us
  ⟨gaps,tree,table,Support.Overlay.splice control format c.plain.tree a.1.rows a.2.rows us,
    Support.Overlay.splice increasing format c.ordered.tree a.1.rows a.2.rows us,
    overlay c.plain_valid,overlay c.ordered_valid,valid.1,valid.2.1,valid.2.2⟩

def reject (s : Session) (status : Status) : Session :=
  ⟨s.env,⟨{s.source.buffer with status},s.source.balanced⟩,s.cache⟩

def edit (s : Session) (p : Patch) : Session :=
  let old := s.source.buffer
  let f := old.file
  let e := p.edit
  if old.revision ≠ p.revision then reject s .stale
  else if ok : e.start + e.count ≤ f.size then
    let x := Direct.plan f s.source.balanced e.start (e.start+e.count) (Nat.le_add_right ..)
    match x.val.extract e.insert with
    | none => reject s .malformed
    | some d =>
      let t := x.property.installWith Group.adaptive d
      have rows := (Group.adaptive.spec x.property d.rows).items
      ⟨s.env,⟨⟨old.revision+1,t.file,(e.move old.selected).filter (allows t.file),.accepted⟩,
        t.balanced⟩,s.cache.install s.source.balanced (Nat.le_add_right ..) ok x.property d.rows rows⟩
  else reject s .malformed

theorem edit_eq (s : Session) (p : Patch) :
    (edit s p).env = s.env ∧ (edit s p).source = Group.adaptive.step s.source p := by
  simp only [edit,Method.step,stepWith,Method.parse]
  split
  · exact ⟨rfl,rfl⟩
  split
  · split <;> rename_i hit <;> rw [hit] <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

def step (s : Session) : Action → Session
  | .bind c v => { s with env := change s.env c v }
  | .edit p => edit s p

theorem history (s : Session) (r : Reference) (env : s.env = r.env)
    (h : Matches s.source.buffer.editor r.raw) (as : List Action) :
    let t := as.foldl step s
    let q := as.foldl spec r
    t.env = q.env ∧ Matches t.source.buffer.editor q.raw := by
  induction as generalizing s r with
  | nil => exact ⟨env,h⟩
  | cons a as ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    · cases a with
      | bind c v => exact congrArg (change · c v) env
      | edit p => exact (edit_eq s p).1.trans env
    · cases a with
      | bind => exact h
      | edit p =>
        simp only [step,spec,(edit_eq s p).2,Method.step,
          stepWith_eq _ Group.adaptive.parse_eq,update_eq _ (Window.canonical.mp h.parsed).2]
        exact h.next p

def answers (s : Session) (k : Nat) :=
  let v := enabled s.env s.source.buffer.file.scope
  (render (Gaps.query 2 k v s.cache.directory),
    render (Support.seek v k 2 s.cache.shared),render (Incremental.Postings.query k v s.cache.absolute))

def pair (s : Session) (k : Nat) :=
  let v := enabled s.env s.source.buffer.file.scope
  (Support.seek v k 2 s.cache.plain.tree, Support.seek v k 2 s.cache.ordered.tree)

theorem pair_eq (s : Session) (k : Nat) :
    let v := enabled s.env s.source.buffer.file.scope
    let a := scan k v format 2 s.source.buffer.file.body.rows
    pair s k = (a,a) := by
  simp only [pair,s.cache.plain_valid.seek_eq,s.cache.ordered_valid.seek_eq]

theorem correct {bs : Bytes} {d : Source} (ok : recognize bs = some d)
    (env : Scope) (focus : Nat) (as : List Action) (k : Nat) :
    let s := as.foldl step (start env d focus)
    let r := as.foldl spec ⟨env,tag bs d focus⟩
    let a := fresh r k
    Matches s.source.buffer.editor r.raw ∧ answers s k = (a,a,a) := by
  intro s r a
  have init := initial ok focus
  rw [← Local.load_eq] at init
  have h : s.env = r.env ∧ Matches s.source.buffer.editor r.raw :=
    history (start env d focus) ⟨env,tag bs d focus⟩ rfl init as
  refine ⟨h.2,?_⟩
  simp only [a,fresh,h.2.parsed,Option.bind_some,answers,s.cache.gaps_valid.query_eq,
    s.cache.shared_valid.seek_eq,s.cache.absolute_valid.query_eq,scan_eq,h.1]
  rfl

theorem balanced_correct {bs : Bytes} {d : Source} (ok : recognize bs = some d)
    (env : Scope) (focus : Nat) (as : List Action) (k : Nat) :
    let s := as.foldl step (start env d focus)
    let r := as.foldl spec ⟨env,tag bs d focus⟩
    Matches s.source.buffer.editor r.raw ∧
      (render (pair s k).1,render (pair s k).2) = (fresh r k,fresh r k) := by
  intro s r
  obtain ⟨h,e⟩ := correct ok env focus as k
  have eq := congrArg (fun a => a.2.1) e
  change render (Support.seek _ k 2 s.cache.shared) = fresh r k at eq
  rw [s.cache.shared_valid.seek_eq] at eq
  exact ⟨h,by rw [pair_eq]; exact Prod.ext eq eq⟩

end StyleRepair.TextEdit.Names.Relative
