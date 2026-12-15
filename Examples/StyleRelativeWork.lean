import Examples.StyleRelative
import Examples.StyleNameWork

/-! Observers of logical work. Replaying a decision in the observer is
separate from the execution it describes. -/
namespace StyleRepair.TextEdit.Names.Relative
open Incremental.Cursor Incremental.Postings Window Window.Direct
abbrev Shared := Support.Tree Key

structure Search where
  visits : Nat := 0
  keys : Nat := 0
  lookups : Nat := 0
  offsets : Nat := 0
  deriving Repr, DecidableEq

def Search.add (a b : Search) : Search :=
  ⟨a.visits+b.visits,a.keys+b.keys,a.lookups+b.lookups,a.offsets+b.offsets⟩

def visible (env : Scope) (h : Linked.Binding) : List Key → Search
  | [] => {}
  | a :: as =>
    let x : Search := {keys := 1,lookups := nameTests env a}
    if enabled env h a then x else x.add (visible env h as)

def sharedCost (env : Scope) (h : Linked.Binding) (k n : Nat) : Shared → Search
  | .empty => {visits := 1}
  | .leaf _ e =>
    let q := if k ≤ n then visible env h e.toList else {}
    {q with visits := 1}
  | .branch s l r =>
    let w : Search := {visits := 1,offsets := 1}
    if n+s.width ≤ k then w else
    let x := if k ≤ n then w.add (visible env h s.keys) else w
    let v := enabled env h
    if k ≤ n && !(s.keys.any v) then x else
    let y := x.add (sharedCost env h k n l)
    if (Support.seek v k n l).isSome then y
    else {y with offsets := y.offsets+1 : Search}.add
      (sharedCost env h k (n+(Support.info l).width) r)

def gapCost (env : Scope) (h : Linked.Binding) (k : Nat) :
    Gaps.Directory Key → Search
  | [] => {}
  | (a,b) :: as =>
    let z := gapCost env h k as
    let cost : Search := {keys := 1,lookups := nameTests env a}
    if enabled env h a then
      let n := 2+b.lead
      let visits := if b.tree.info.hits n k then (b.tree.seek n k).visits else 0
      z.add {cost with visits,offsets := 1}
    else z.add cost

structure Branches where
  visits : Nat := 0
  copies : Nat := 0
  comparisons : Nat := 0
  entries : Nat := 0
  deriving Repr, DecidableEq

def Branches.add (a b : Branches) : Branches :=
  ⟨a.visits+b.visits,a.copies+b.copies,a.comparisons+b.comparisons,a.entries+b.entries⟩

def merging (l r : Shared) : Branches :=
  let a := Support.info l
  let b := Support.info r
  if a.count = 0 || b.count = 0 then {}
  else {copies := 1, comparisons := (a.keys.map fun k => tests (k == ·) b.keys).sum,
        entries := (a.keys.filter (· ∉ b.keys)).length}

def cutsCost (left : Bool) (i : Nat) : Shared → Branches
  | .empty | .leaf .. => {visits := 1}
  | .branch s l r =>
    let one : Branches := {visits := 1}
    if i = 0 || s.count ≤ i then one else
    let c := (Support.info l).count
    if left then
      if i ≤ c then one.add (cutsCost true i l)
      else one.add ((cutsCost true (i-c) r).add (merging l (Support.take (i-c) r)))
    else
      if i < c then one.add ((cutsCost false i l).add (merging (Support.drop i l) r))
      else one.add (cutsCost false (i-c) r)

def assembleCost : Shared → Branches
  | .empty => {}
  | .leaf _ e => {copies := 1,entries := e.toList.length}
  | .branch _ l r => (merging l r).add ((assembleCost l).add (assembleCost r))

def sharedEdit (t : Shared) (a b : Size) (us : List Line) :=
  let k := (Support.info t).count-b.rows
  let l := Support.take a.rows t
  let r := Support.drop k t
  let u := Support.decorate format (Weight.build measure us)
  let c := (cutsCost true a.rows t).add (cutsCost false k t)
  let d := (merging u r).add (merging l (Support.glue u r))
  c.add (d.add (assembleCost u))

def height : Shared → Nat
  | .empty => 0
  | .leaf .. => 1
  | .branch _ l r => 1 + max (height l) (height r)

def stored : Shared → Nat
  | .empty => 0
  | .leaf _ e => e.toList.length
  | .branch s l r => s.keys.length + stored l + stored r

structure Spans where
  visits : Nat := 0
  leaves : Nat := 0
  calls : Nat := 0
  copies : Nat := 0
  deriving Repr, DecidableEq

def Spans.add (a b : Spans) : Spans :=
  ⟨a.visits+b.visits,a.leaves+b.leaves,a.calls+b.calls,a.copies+b.copies⟩

def gapEdit (k : Key) (b : Gaps.Block) (lo hi : Nat) (us : List Line) : Spans :=
  let back : Spans :=
    if b.lead < hi then
      match Weight.side .suffixRows b.tree (hi-b.lead-1) with
      | none => {}
      | some a => ⟨a.visits,0,a.calls,a.copies⟩
    else {}
  let r := b.rest hi
  let ds := (Gaps.encode format k r.lead us).2
  let u := Weight.join (Weight.build Gaps.layout ds) r.tree
  let mid : Spans := ⟨0,ds.length,u.calls,ds.length-1+u.copies⟩
  let front : Spans :=
    if b.lead < lo then
      match Weight.side .prefixRows b.tree (lo-b.lead-1) with
      | none => {}
      | some a =>
        let x := Weight.join a.tree (Tree.single Gaps.layout
          (a.offset+(Gaps.prepend format k us r).lead))
        let y := Weight.join x.tree u.tree
        ⟨a.visits,1,a.calls+x.calls+y.calls,a.copies+x.copies+y.copies⟩
    else {}
  front.add (mid.add back)

def gapEdits (t : Gaps.Directory Key) (w lo hi : Nat) (us : List Line) :=
  let keys := t.map Prod.fst ++ us.filterMap format.key
  let ks := keys.eraseDups
  let work := ks.map fun k => gapEdit k (Gaps.find k w t) lo hi us
  let search := (ks.map fun k => tests (fun p => p.1 == k) t).sum
  (distinctCost [] keys,search,ks.length,ks.length * us.length,work.foldl Spans.add {})

def retained (s : Session) :=
  let t := s.cache.directory
  let spans := (t.map fun x => x.2.tree.info.count).sum
  (t.length,spans,2*spans-t.length,height s.cache.shared,stored s.cache.shared)

def queryWork (s : Session) (k : Nat) :=
  let h := s.source.buffer.file.scope
  let t := s.cache.absolute
  let abs := (t.length,(t.map fun b => nameTests s.env b.key).sum,
    (t.map (bucketCost s.env h k)).sum)
  (scanCost s.env h k 2 s.source.buffer.file.body.rows,abs,
    gapCost s.env h k s.cache.directory,sharedCost s.env h k 2 s.cache.shared)

def editWork (s : Session) (p : Patch) : IO Unit := do
  let f := s.source.buffer.file
  let e := p.edit
  let w := Group.adaptive.work s.source p
  IO.println s!"source {repr (w.visits,w.frames,w.fresh,w.internal,w.calls,w.copies,w.roles)}"
  if s.source.buffer.revision ≠ p.revision then return
  if e.start + e.count ≤ f.size then
    let x := Direct.plan f s.source.balanced e.start (e.start+e.count) (Nat.le_add_right ..)
    let z := x.val
    let boundaries := firstByte z.after && firstByte z.ending
    let parse := boundaries && (decode e.insert).isSome
    let bytes := if parse then z.head.length+z.before.length+e.insert.length+z.ending.length else 0
    IO.println s!"decode {if boundaries then e.insert.length else 0} recognize {bytes}"
    let some d := z.extract e.insert | return
    let (a,b) := survivors z.path
    let width := f.body.val.info.width
    let hi := width-b.bytes
    let prev := s.cache.absolute.flatMap Bucket.hits
    IO.println s!"local {repr (a.bytes,hi,2*prev.length,(prev.filter (2+hi ≤ ·)).length)}"
    IO.println s!"gaps {repr (gapEdits s.cache.directory width a.bytes hi d.rows)}"
    IO.println s!"shared {repr (sharedEdit s.cache.shared a b d.rows)}"

end StyleRepair.TextEdit.Names.Relative
