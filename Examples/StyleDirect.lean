import Applications.Incremental.WeightReplace
import Examples.StyleJoin

/-! Read the two boundary fragments and retain siblings. Only after
recognition succeeds do we build any new measured nodes. -/
namespace StyleRepair.TextEdit.Window.Direct
open Incremental.Cursor Incremental.Splice Weight Local

structure Job where
  head : Bytes
  before : Bytes
  after : Bytes
  ending : Bytes
  path : Weight.Path Line Unit
  visits : Nat
  sameLeaf : Bool

structure Ready (a b : Cut) (z : Job) : Prop where
  head : z.head = a.head
  before : z.before = a.before
  after : z.after = a.after
  ending : z.ending = b.after
  fits : Fits measure z.path a.left.rows b.right.rows
  light : z.path.Light
  focus : z.sameLeaf → ∃ t, Weight.Focus measure z.path t
  frames : z.path.frames ≤ z.visits + 1
  visits : z.visits ≤ a.visits + b.visits

def plan (f : File) (h : Balanced measure f.body.val) (i j : Nat) (le : i ≤ j) :
    { z // Ready (edge f h i).cut (edge f h j).cut z } :=
  let head := record (Linked.header f.scope)
  if lo : i < 2 then
    if hi : j < 2 then
      ⟨⟨[],head.take i,head.drop i,head.drop j,.right .hole f.body.val,0,false⟩,by
        simp only [edge,lo,hi,ite_true]
        exact ⟨rfl,rfl,rfl,rfl,.right .hole h,⟨trivial,Nat.zero_le _⟩,by simp,le_rfl,le_rfl⟩⟩
    else if hj : j-2 < f.body.val.info.width then
      let z := gather .suffixRows h (j-2) hj
      ⟨⟨[],head.take i,head.drop i,(record z.val.item.text).drop z.val.offset,
          z.val.path,z.val.visits,false⟩,by
        simp only [edge,lo,hi,hj,ite_true,ite_false,dite_true]
        exact ⟨rfl,rfl,rfl,by simp only [z.property.item,z.property.offset],
          z.property.outside,z.property.light,by simp,
          z.property.frames.le.trans (Nat.le_succ _),z.property.visits.le.trans (Nat.le_add_left ..)⟩⟩
    else
      ⟨⟨[],head.take i,head.drop i,[],.hole,0,false⟩,by
        simp only [edge,lo,hi,hj,ite_true,ite_false,dite_false]
        exact ⟨rfl,rfl,rfl,rfl,.hole,trivial,by simp,Nat.zero_le _,le_rfl⟩⟩
  else
    have hi : ¬ j < 2 := by omega
    if hj : j-2 < f.body.val.info.width then
      have lt := Nat.sub_le_sub_right le 2
      let z := collectRange h (i-2) (j-2) lt hj
      let b := record z.val.first.text
      ⟨⟨head,b.take z.val.start,b.drop z.val.start,(record z.val.last.text).drop z.val.stop,
          z.val.path,z.val.visits,z.val.sameLeaf⟩,by
        simp only [edge,lo,hi,hj,lt.trans_lt hj,ite_false,dite_true]
        refine ⟨rfl,?_,?_,?_,z.property.fits,z.property.light,
          fun e => ⟨_,z.property.focus e⟩,z.property.frames.le.trans (Nat.le_succ _),
          z.property.visits.le⟩ <;>
          simp only [b,z.property.first,z.property.start,z.property.last,z.property.stop]⟩
    else if li : i-2 < f.body.val.info.width then
      let z := gather .prefixRows h (i-2) li
      let b := record z.val.item.text
      ⟨⟨head,b.take z.val.offset,b.drop z.val.offset,[],z.val.path,z.val.visits,false⟩,by
        simp only [edge,lo,hi,hj,li,ite_false,dite_true,dite_false]
        refine ⟨rfl,?_,?_,rfl,z.property.outside,z.property.light,by simp,
          z.property.frames.le.trans (Nat.le_succ _),
          z.property.visits.le⟩ <;> simp only [b,z.property.item,z.property.offset]⟩
    else
      ⟨⟨head,[],[],[],.left f.body.val .hole,0,false⟩,by
        simp only [edge,lo,hi,hj,li,ite_false,dite_false]
        refine ⟨rfl,rfl,rfl,rfl,?_,⟨trivial,Nat.zero_le _⟩,by simp,le_rfl,le_rfl⟩
        simpa [Index.rows,Index.nil,Tree.items] using Fits.left h Fits.hole⟩

def Job.extract (z : Job) (paste : Bytes) :=
  if firstByte z.after && firstByte z.ending && (decode paste).isSome then
    recognize (z.head ++ (z.before ++ (paste ++ z.ending)))
  else none

variable {a b : Cut} {z : Job}

structure Method where
  run : Job → List Line → Result Line Unit
  limit : Nat → Nat → Nat
  spec : ∀ {a b z}, Ready a b z → ∀ xs,
    Replaced measure z.path limit (a.left.rows ++ xs ++ b.right.rows) (run z xs)

def direct : Method where
  run z xs := plug z.path (build measure xs)
  limit n k := n * (1 + rank k)
  spec := by
    intro a b z h xs
    obtain ⟨cost,eq⟩ := h.fits.plug_spec (build_spec measure xs).1
    rw [(build_spec measure xs).2.1] at eq
    exact ⟨cost.balanced,eq,cost.calls,cost.copies⟩

def Ready.installWith (r : Ready a b z) (u : Method) (d : Source) : Packed :=
  let ok := (u.spec r d.rows).balanced
  ⟨⟨d.scope,⟨_,ok.valid⟩⟩,ok⟩

theorem Ready.installWith_eq (r : Ready a b z) (u : Method) (d : Source) :
    (r.installWith u d).file.source = (assemble a b d).source := by
  have eq := (u.spec r d.rows).items
  simp [File.source,assemble]
  simp [installWith,Index.rows] at eq ⊢
  rw [eq]

def Ready.install (r : Ready a b z) := r.installWith direct

theorem Ready.install_eq (r : Ready a b z) (d : Source) :
    (r.install d).file.source = (assemble a b d).source := r.installWith_eq direct d

def Method.parse (u : Method) (f : File) (h : Balanced measure f.body.val) (e : Edit UInt8) :=
  if e.start + e.count ≤ f.size then
    let x := plan f h e.start (e.start+e.count) (Nat.le_add_right ..)
    (x.val.extract e.insert).map (x.property.installWith u)
  else none

theorem Method.parse_eq (u : Method) (f : File) (h : Balanced measure f.body.val) (e : Edit UInt8) :
    (u.parse f h e).map (fun t => t.file.source) = (reparse f e).map File.source := by
  rw [← Local.parse_eq f h]
  unfold Method.parse Local.parse
  split
  · let x := plan f h e.start (e.start+e.count) (Nat.le_add_right ..)
    have r := x.property
    have eq : x.val.extract e.insert = extract (edge f h e.start).cut
        (edge f h (e.start+e.count)).cut e.insert := by
      simp only [Job.extract,extract,fragment,r.head,r.before,r.after,r.ending]
    simp only [Option.map_map,Function.comp_def,Ready.installWith_eq,
      combine_eq]
    exact congrArg (Option.map _) eq
  · rfl

def Method.step (u : Method) := stepWith u.parse

def parse := direct.parse
def step := direct.step

theorem parse_eq (f : File) (h : Balanced measure f.body.val) (e : Edit UInt8) :
    (parse f h e).map (fun t => t.file.source) = (reparse f e).map File.source :=
  direct.parse_eq f h e

theorem Method.correct (method : Method) {bs : Bytes} {d : Source} (h : recognize bs = some d)
    (k : Nat) (ps : List Patch) :
    let s := (ps.foldl method.step (load d k)).buffer
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.editor r ∧ s.file.source.encode = r.data ∧ focused s = reference r :=
  correct_of_parse method.parse method.parse_eq h k ps

theorem correct {bs : Bytes} {d : Source} (h : recognize bs = some d)
    (k : Nat) (ps : List Patch) :
    let s := (ps.foldl step (load d k)).buffer
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.editor r ∧ s.file.source.encode = r.data ∧ focused s = reference r :=
  Direct.direct.correct h k ps

end StyleRepair.TextEdit.Window.Direct
