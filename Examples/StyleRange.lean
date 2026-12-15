import Applications.Incremental.WeightRange
import Examples.StyleJoinWork

/-! Preserve the retained subtree and both exposed byte fragments at
each endpoint. Only the prefix of the first cut and suffix of the last
are demanded by the style parser. -/
namespace StyleRepair.TextEdit.Window.RangeEdit
open Incremental.Cursor Incremental.Splice Weight Local Side

def kept (s : Side) (a : Edge) : Rows :=
  match s with
  | .prefixRows => a.cut.left
  | .suffixRows => a.cut.right

structure Keeps (s : Side) (a b : Edge) : Prop where
  rows : kept s a = kept s b
  head : a.cut.head = b.cut.head
  before : a.cut.before = b.cut.before
  after : a.cut.after = b.cut.after
  visits : a.cut.visits = b.cut.visits
  calls : a.calls ≤ b.calls
  copies : a.cut.copies ≤ b.cut.copies

theorem Keeps.refl (s : Side) (a : Edge) : Keeps s a a :=
  ⟨rfl,rfl,rfl,rfl,rfl,le_rfl,le_rfl⟩

variable (f : File) (h : Balanced measure f.body.val)
abbrev EndAt (s : Side) (k : Nat) := { a : Edge // Keeps s a (edge f h k) }

def trim (s : Side) (head : Bytes) (a : Half Line Unit) (ok : Balanced measure a.tree) : Edge :=
  let b := record a.item.text
  match s with
  | .prefixRows =>
    ⟨⟨head,⟨_,ok.valid⟩,b.take a.offset,b.drop a.offset,.nil,a.visits,a.copies⟩,
      ok,.empty,a.calls⟩
  | .suffixRows =>
    ⟨⟨head,.nil,b.take a.offset,b.drop a.offset,⟨_,ok.valid⟩,a.visits,a.copies⟩,
      .empty,ok,a.calls⟩

def inside (s : Side) (k : Nat) (lo : 2 ≤ k) (hi : k-2 < f.body.val.info.width)
    (a : Half Line Unit)
    (pa : Projects a (s.survivor (divide h (k-2) hi).val) (divide h (k-2) hi).val) :
    EndAt f h s k :=
  ⟨trim s (record (Linked.header f.scope)) a (pa.balanced (divide h _ hi).property.1), by
    unfold edge
    simp only [ite_eq_right (Nat.not_lt.mpr lo), dite_eq_left hi]
    cases s <;> refine ⟨Subtype.ext pa.tree,rfl,?_,?_,pa.visits,pa.calls,pa.copies⟩ <;>
      simp only [trim,pa.item,pa.offset]⟩

def endpoint (s : Side) (k : Nat) : EndAt f h s k :=
  if lo : 2 ≤ k then
    if hi : k-2 < f.body.val.info.width then
      let a := takeSide s h (k-2) hi
      inside f h s k lo hi a.val a.property.1
    else ⟨edge f h k,.refl ..⟩
  else ⟨edge f h k,.refl ..⟩

inductive Plan where
  | full
  | equal
  | sides
  | shared
  deriving Repr, DecidableEq

structure Ends (i j : Nat) where
  first : EndAt f h prefixRows i
  last : EndAt f h suffixRows j
  saved : Nat := 0
  reused : Bool := false

def separate (i j : Nat) : Ends f h i j :=
  ⟨endpoint f h prefixRows i,endpoint f h suffixRows j,0,false⟩

def joint (i j : Nat) (le : i ≤ j) : Ends f h i j :=
  if lo : 2 ≤ i then
    if hi : j-2 < f.body.val.info.width then
      let z := takeSpan h (i-2) (j-2) (Nat.sub_le_sub_right le _) hi
      ⟨inside f h prefixRows i lo (by omega) z.val.first z.property.1.first,
       inside f h suffixRows j (by omega) hi z.val.last z.property.1.last,
       z.val.shared,false⟩
    else separate f h i j
  else separate f h i j

def ends (plan : Plan) (i j : Nat) (le : i ≤ j) : Ends f h i j :=
  match plan with
  | .full => ⟨⟨edge f h i,.refl ..⟩,⟨edge f h j,.refl ..⟩,0,false⟩
  | .equal =>
    if eq : i = j then
      let a := edge f h i
      ⟨⟨a,.refl ..⟩,⟨a,by rw [← eq]; exact .refl ..⟩,a.cut.visits,true⟩
    else ⟨⟨edge f h i,.refl ..⟩,⟨edge f h j,.refl ..⟩,0,false⟩
  | .sides => separate f h i j
  | .shared => joint f h i j le

variable {a b x y : Edge}

theorem extract_eq (l : Keeps prefixRows a x) (r : Keeps suffixRows b y) (paste : Bytes) :
    extract a.cut b.cut paste = extract x.cut y.cut paste := by
  simp only [extract, fragment, l.head, l.before, l.after, r.after]

theorem combine_eq (l : Keeps prefixRows a x) (r : Keeps suffixRows b y) :
    combine a b = combine x y := by
  have left : a.cut.left = x.cut.left := l.rows
  have right : b.cut.right = y.cut.right := r.rows
  funext d
  rcases a with ⟨⟨_,L,_,_,_,_,_⟩,_,_,_⟩
  rcases b with ⟨⟨_,_,_,_,R,_,_⟩,_,_,_⟩
  change L = _ at left
  change R = _ at right
  subst L R
  rfl

def parse (plan : Plan) (e : Edit UInt8) :=
  if e.start + e.count ≤ f.size then
    let z := ends f h plan e.start (e.start + e.count) (Nat.le_add_right ..)
    (extract z.first.val.cut z.last.val.cut e.insert).map (combine z.first.val z.last.val)
  else none

theorem parse_eq (plan : Plan) (e : Edit UInt8) : parse f h plan e = Local.parse f h e := by
  unfold parse Local.parse
  split
  · let z := ends f h plan e.start (e.start + e.count) (Nat.le_add_right ..)
    dsimp only
    rw [extract_eq z.first.property z.last.property, combine_eq z.first.property z.last.property]
  · rfl

def step (plan : Plan) (s : State) (p : Patch) : State :=
  let b := s.buffer
  if b.revision ≠ p.revision then ⟨{b with status := .stale},s.balanced⟩
  else match parse b.file s.balanced plan p.edit with
  | none => ⟨{b with status := .malformed},s.balanced⟩
  | some t =>
    ⟨⟨b.revision+1,t.file,(p.edit.move b.selected).filter (allows t.file),.accepted⟩,t.balanced⟩

theorem step_eq (plan : Plan) : step plan = Local.step := by
  funext s p
  simp only [step, Local.step, parse_eq]
  split
  · rfl
  cases Local.parse s.buffer.file s.balanced p.edit <;> rfl

theorem correct (plan : Plan) {bs : Bytes} {d : Source} (ok : recognize bs = some d)
    (k : Nat) (ps : List Patch) :
    let s := (ps.foldl (step plan) (load d k)).buffer
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.editor r ∧ s.file.source.encode = r.data ∧ focused s = reference r := by
  rw [step_eq]
  exact Local.correct ok k ps

end StyleRepair.TextEdit.Window.RangeEdit
