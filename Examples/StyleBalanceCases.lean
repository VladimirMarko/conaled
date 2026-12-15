import Examples.StyleBalanceCost
import Examples.StyleReparseCases

namespace StyleRepair.TextEdit.Window.Balance
open Incremental.Cursor

example (ps : List Patch) :
    let s := ps.foldl (updateWith bulk) (loadSource pair 4)
    Matches s.editor (oracle ps) ∧ focused s = reference (oracle ps) := by
  rw [bulk_history]
  exact ⟨(correct 1 parsed 4 ps).1, (correct 1 parsed 4 ps).2.2⟩

example (ps : List Patch) :
    let t := ps.foldl (periodic 8) large
    focused t = reference (ps.foldl applyRaw (tag many.encode many 128)) :=
  (correct 8 many_parsed 128 ps).2.2

example : (periodic 1 (run [accent]) middle).editor =
    { (run [accent]).editor with status := .malformed } ∧
    (periodic 1 (run [accent]) replace).status = .stale ∧
    (periodic 8 large eraseBody).selected = none ∧
    (updateWith bulk (run []) duplicate).selected = some 6 := by decide

def prepends := (List.range 64).map fun i => change i 2 0 "x\n"
def distant := (List.range 64).map fun i =>
  change i (if i % 2 = 0 then 2 else 128) 1 (if i % 4 < 2 then "S" else "x")
def headers := (List.range 64).map fun i => change i 0 1 (if i % 2 = 0 then "1" else "0")

example : height (prepends.foldl (updateWith bulk) (run [])) ≤
    Index.limit (count (prepends.foldl (updateWith bulk) (run []))) :=
  bulk_bound pair 4 prepends

example (ps : List Patch) :
    let s := ps.foldl (periodic 8) (loadSource many 66)
    let cap := Index.limit (count s) + 21
    (search s.file 66).2 ≤ cap ∧
      (splitAtByte s.file 2).visits + (splitAtByte s.file 128).visits ≤ 2 * cap ∧
      (splitAtByte s.file 2).copies + (splitAtByte s.file 128).copies ≤ 2 * (cap - 1) :=
  paths (period := 8) (by decide) many 66 ps 2 128 66

example (f : File) : (reshape f).body = f.body.repack := Index.reshape_repack _

example :
    let t := (run [accent]).file.body
    t.reshape.val.info = t.val.info ∧
      ∃ cut, t.reshape.val.partition 4 = some cut ∧
        cut.view = ([⟨.named,['é']⟩],useX,0,[]) := by
  intro t
  obtain ⟨eq, cut, hit, view⟩ := Index.reshape_cut t 4 (by decide +revert)
  refine ⟨eq,cut,hit,view.trans ?_⟩
  rfl

inductive Plan where
  | loose
  | every (period : Nat)
  | direct
  deriving Repr, DecidableEq

def Plan.step : Plan → Buffer → Patch → Buffer
  | .loose => update
  | .every n => periodic n
  | .direct => updateWith bulk

/-- Cumulative logical work. Joins exclude copied split nodes. The slow
control charges the rendered record widths including LF at each reset. -/
structure Totals where
  paths : Nat := 0
  copies : Nat := 0
  roles : Nat := 0
  fresh : Nat := 0
  joins : Nat := 0
  scans : Nat := 0
  resets : Nat := 0
  slowBytes : Nat := 0
  endpoints : Nat := 0
  recognition : Nat := 0
  deriving Repr, DecidableEq

private def account (plan : Plan) (s : Buffer) (p : Patch) (t : Buffer) (old : Totals) :
    Totals := Id.run do
  let w := work s p
  let charged := {old with
    paths := old.paths + w.paths
    copies := old.copies + w.copies
    endpoints := old.endpoints + w.endpoints
    recognition := old.recognition + w.localBytes }
  if t.status != .accepted then return charged
  let e := p.edit
  let a := splitAtByte s.file e.start
  let b := splitAtByte s.file (e.start + e.count)
  let l := a.left.val
  let r := b.right.val
  let made := {charged with fresh := old.fresh + w.newRows}
  if plan = .direct then
    let role := ((e.move s.selected).map fun k => (search t.file k).2).getD 0
    return {made with
      roles := old.roles + role
      joins := old.joins + (count t - 1)
      scans := old.scans + l.nodes + r.nodes
      resets := old.resets + 1 }
  -- Replay the two joins on the actual shapes. A valid node can have count zero.
  let parsedRows := ((recognize (fragment a b e.insert)).map Source.rows).getD []
  let center := (Index.build (m := measure) parsedRows).val
  let first := Tree.glueCost l center
  let second := Tree.glueCost (l.glue center) r
  let joined := {made with
    roles := old.roles + w.role
    joins := old.joins + (w.newRows - 1) + first + second }
  let .every n := plan | return joined
  if !(due n s t) then return joined
  return {joined with
    joins := joined.joins + (count t - 1)
    scans := old.scans + (update s p).file.body.val.nodes
    resets := old.resets + 1
    slowBytes := old.slowBytes + t.file.body.val.info.width }

def trace (plan : Plan) (s : Buffer) (ps : List Patch) :=
  ps.foldl (fun (b,w) p =>
    let t := plan.step b p
    (t, account plan b p t w)) (s, ({} : Totals))

def trial (plan : Plan) (s : Buffer) (ps : List Patch) :=
  let (t,w) := trace plan s ps
  (t.revision,t.status,t.selected,height t,t.file.body.val.nodes,w)

def compare (s : Buffer) (ps : List Patch) :=
  [Plan.loose, .every 8, .direct].map fun plan => trial plan s ps

-- Same count and overall width, with the long comment shifted off the cut.
def longFirst := big [huge,useX,useX]
def longMiddle := big [useX,huge,useX]

example : (trace (.every 1) (run [accent]) [middle,replace]).2 =
    { paths := 4, endpoints := 8 } ∧
    (trace (.every 8) large [eraseBody]).2.resets = 1 ∧
    (trace .direct (run []) [longEdit]).2.fresh = 17 :=
  ⟨by decide, by decide, by decide⟩

-- The left survivor on an EOF insertion and the right survivor on a
-- header split can each be a nonempty tree with no rows.
private def hollow : Buffer :=
  ⟨0, ⟨none, ⟨Tree.cat .empty .empty, .cat .empty .empty⟩⟩, none, .accepted⟩

example : (trace .loose hollow [change 0 2 0 "x\n"]).2.joins = 1 ∧
    (trace (.every 8) hollow [change 0 0 1 "1\nx"]).2.joins = 1 := by decide

end StyleRepair.TextEdit.Window.Balance
