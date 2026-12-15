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

structure Ready (a b : Cut) (z : Job) : Prop where
  head : z.head = a.head
  before : z.before = a.before
  after : z.after = a.after
  ending : z.ending = b.after
  fits : Fits measure z.path a.left.rows b.right.rows
  frames : z.path.frames ≤ z.visits + 1
  visits : z.visits ≤ a.visits + b.visits

def plan (f : File) (h : Balanced measure f.body.val) (i j : Nat) (le : i ≤ j) :
    { z // Ready (edge f h i).cut (edge f h j).cut z } :=
  let head := record (Linked.header f.scope)
  if lo : i < 2 then
    if hi : j < 2 then
      ⟨⟨[],head.take i,head.drop i,head.drop j,.right .hole f.body.val,0⟩,by
        simp only [edge,lo,hi,ite_true]
        exact ⟨rfl,rfl,rfl,rfl,.right .hole h,le_rfl,le_rfl⟩⟩
    else if hj : j-2 < f.body.val.info.width then
      let z := gather .suffixRows h (j-2) hj
      ⟨⟨[],head.take i,head.drop i,(record z.val.item.text).drop z.val.offset,
          z.val.path,z.val.visits⟩,by
        simp only [edge,lo,hi,hj,ite_true,ite_false,dite_true]
        exact ⟨rfl,rfl,rfl,by simp only [z.property.item,z.property.offset],
          z.property.outside,z.property.frames.le.trans (Nat.le_succ _),z.property.visits.le.trans (Nat.le_add_left ..)⟩⟩
    else
      ⟨⟨[],head.take i,head.drop i,[],.hole,0⟩,by
        simp only [edge,lo,hi,hj,ite_true,ite_false,dite_false]
        exact ⟨rfl,rfl,rfl,rfl,.hole,Nat.zero_le _,le_rfl⟩⟩
  else
    have hi : ¬ j < 2 := by omega
    if hj : j-2 < f.body.val.info.width then
      have lt := Nat.sub_le_sub_right le 2
      let z := collectRange h (i-2) (j-2) lt hj
      let b := record z.val.first.text
      ⟨⟨head,b.take z.val.start,b.drop z.val.start,(record z.val.last.text).drop z.val.stop,
          z.val.path,z.val.visits⟩,by
        simp only [edge,lo,hi,hj,lt.trans_lt hj,ite_false,dite_true]
        refine ⟨rfl,?_,?_,?_,z.property.fits,z.property.frames.le.trans (Nat.le_succ _),
          z.property.visits.le⟩ <;>
          simp only [b,z.property.first,z.property.start,z.property.last,z.property.stop]⟩
    else if li : i-2 < f.body.val.info.width then
      let z := gather .prefixRows h (i-2) li
      let b := record z.val.item.text
      ⟨⟨head,b.take z.val.offset,b.drop z.val.offset,[],z.val.path,z.val.visits⟩,by
        simp only [edge,lo,hi,hj,li,ite_false,dite_true,dite_false]
        refine ⟨rfl,?_,?_,rfl,z.property.outside,z.property.frames.le.trans (Nat.le_succ _),
          z.property.visits.le⟩ <;> simp only [b,z.property.item,z.property.offset]⟩
    else
      ⟨⟨head,[],[],[],.left f.body.val .hole,0⟩,by
        simp only [edge,lo,hi,hj,li,ite_false,dite_false]
        refine ⟨rfl,rfl,rfl,rfl,?_,le_rfl,le_rfl⟩
        simpa [Index.rows,Index.nil,Tree.items] using Fits.left h Fits.hole⟩

def Job.extract (z : Job) (paste : Bytes) :=
  if firstByte z.after && firstByte z.ending && (decode paste).isSome then
    recognize (z.head ++ (z.before ++ (paste ++ z.ending)))
  else none

variable {a b : Cut} {z : Job}

def Ready.install (r : Ready a b z) (d : Source) : Packed :=
  let ok := (r.fits.plug_spec (build_spec measure d.rows).1).1.balanced
  ⟨⟨d.scope,⟨_,ok.valid⟩⟩,ok⟩

theorem Ready.install_eq (r : Ready a b z) (d : Source) :
    (r.install d).file.source = (assemble a b d).source := by
  have eq := (r.fits.plug_spec (build_spec measure d.rows).1).2
  simp [File.source,assemble]
  simp [install,Index.rows] at eq ⊢
  rw [eq,(build_spec measure d.rows).2.1]

def parse (f : File) (h : Balanced measure f.body.val) (e : Edit UInt8) :=
  if e.start + e.count ≤ f.size then
    let x := plan f h e.start (e.start+e.count) (Nat.le_add_right ..)
    (x.val.extract e.insert).map x.property.install
  else none

theorem parse_eq (f : File) (h : Balanced measure f.body.val) (e : Edit UInt8) :
    (parse f h e).map (fun t => t.file.source) = (reparse f e).map File.source := by
  rw [← Local.parse_eq f h]
  unfold parse Local.parse
  split
  · let x := plan f h e.start (e.start+e.count) (Nat.le_add_right ..)
    have r := x.property
    have eq : x.val.extract e.insert = extract (edge f h e.start).cut
        (edge f h (e.start+e.count)).cut e.insert := by
      simp only [Job.extract,extract,fragment,r.head,r.before,r.after,r.ending]
    simp only [Option.map_map,Function.comp_def,Ready.install_eq,
      combine_eq]
    exact congrArg (Option.map _) eq
  · rfl

def step := stepWith parse

theorem correct {bs : Bytes} {d : Source} (h : recognize bs = some d)
    (k : Nat) (ps : List Patch) :
    let s := (ps.foldl step (load d k)).buffer
    let r := ps.foldl applyRaw (tag bs d k)
    Matches s.editor r ∧ s.file.source.encode = r.data ∧ focused s = reference r :=
  correct_of_parse parse parse_eq h k ps

end StyleRepair.TextEdit.Window.Direct
