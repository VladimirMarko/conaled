import Examples.StyleDiagnosticWork
import Examples.StyleGroupCases

namespace StyleRepair.TextEdit.Window.Diagnostic
open Incremental.Cursor Weight

example (ps : List Patch) (p : Patch) (k : Nat) :
    let s := ps.foldl step (Diagnostic.start pair 4)
    let n := Local.rows (step s p).state
    focused s.state.buffer = reference (oracle ps) ∧
    (s.indexes.query k).answer = next (oracle ps) k ∧
    Bounds s.indexes.absent.tree.height n (extra s p).1 ∧
    Bounds s.indexes.present.tree.height n (extra s p).2 :=
  ⟨(correct parsed 4 ps k).2.2.1,(correct parsed 4 ps k).2.2.2.1,extra_bound _ _⟩

example (a b : Bool) (xs : List Line) (k : Nat) :
    first k (Linked.rebuild (Source.mk (some a) xs).doc).issues =
    first k (Linked.rebuild (Source.mk (some b) xs).doc).issues :=
  (equivalent (some a) (some b)).mpr rfl xs k

example (s : Session) (k : Nat) :
    let d := s.state.buffer.file.source
    (s.indexes.query k).answer = (search (eager d) k).answer ∧
    (s.indexes.query k).answer = (scan d.scope.isSome k 2 d.rows).answer :=
  ⟨(s.indexes.correct k).1.trans (eager_eq _ _).symm,
   (s.indexes.correct k).1.trans (scan_eq _ _).symm⟩

private def sample : Source := ⟨none,[⟨.upper,['é']⟩,useX,useX]⟩
private def initial := Diagnostic.start sample 6
private def interior := change 0 4 0 "x"
private def bound := step initial (change 0 0 1 "0")
private def blue := step bound (change 1 0 1 "1")
private def clear := step blue (change 2 0 1 "-")

example : recognize (bytes "-\nSé\nx\nx\n") = some sample ∧
    (initial.indexes.query 2).answer = some (2,.oldSpelling) ∧
    (initial.indexes.query 4).answer = some (6,.unbound) ∧
    (initial.indexes.query 6).answer = some (6,.unbound) ∧
    (initial.indexes.query 7).answer = some (8,.unbound) ∧
    initial.indexes.query 9 = ⟨none,1⟩ := by decide

example : (step initial interior).state.buffer.status = .malformed ∧
    (step bound interior).state.buffer.status = .stale ∧
    extra initial interior = ({},{}) ∧ extra bound interior = ({},{}) ∧
    bound.indexes.query 4 = ⟨none,1⟩ ∧
    blue.indexes.query 4 = ⟨none,1⟩ ∧
    focused bound.state.buffer = some ⟨6,⟨useX,some (.literal false)⟩,[]⟩ ∧
    focused blue.state.buffer = some ⟨6,⟨useX,some (.literal true)⟩,[]⟩ ∧
    (clear.indexes.query 4).answer = some (6,.unbound) := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩

-- The current report conceals a future dependency.
private def hidden (t : Token) : Source := ⟨some false,[⟨t,[]⟩,⟨.upper,[]⟩]⟩
private def reveal (t : Token) :=
  (step (Diagnostic.start (hidden t) 2) (change 0 0 1 "-")).indexes.query 0

example : (Linked.rebuild (hidden .named).doc).issues =
    (Linked.rebuild (hidden .stamp).doc).issues ∧
    (reveal .named).answer = some (2,.unbound) ∧
    (reveal .stamp).answer = some (4,.oldSpelling) := by decide

-- Even both reports together forget a comment character that a later
-- LF insertion can promote to a token.
private def split (e : Linked.Binding) (c : Char) : Source := ⟨e,[⟨.stamp,[c]⟩]⟩
example (e : Linked.Binding) (k : Nat) :
    first k (Linked.rebuild (split e 'S').doc).issues =
    first k (Linked.rebuild (split e 's').doc).issues :=
  (future_iff [⟨.stamp,['S']⟩] [⟨.stamp,['s']⟩]).mpr rfl e k

private def promote (c : Char) :=
  (step (Diagnostic.start (split none c) 2) (change 0 3 0 "\n")).indexes.query 0

example (e : Linked.Binding) :
    (Linked.rebuild (split e 'S').doc).issues = (Linked.rebuild (split e 's').doc).issues ∧
    (promote 'S').answer = some (4,.oldSpelling) ∧ (promote 's').answer = none :=
  ⟨by cases e <;> rfl,by decide,by decide⟩

example : (step (Diagnostic.start pair 4) duplicate).state.buffer.selected = some 6 ∧
    ((step (Diagnostic.start pair 4) appendUse).indexes.query 6).answer = some (6,.unbound) ∧
    ((step initial (change 0 0 6 "0\nS\n")).indexes.query 2).answer = some (2,.oldSpelling) :=
  ⟨by decide,by decide,by decide⟩

-- Losing the tracked occurrence does not disable the diagnostic cursor.
example : (step (Diagnostic.start pair 4) replace).state.buffer.selected = none ∧
    ((step (Diagnostic.start pair 4) replace).indexes.query 4).answer = some (4,.unbound) :=
  ⟨by decide,by decide⟩

structure Totals where
  sourceVisits : Nat := 0
  sourceCalls : Nat := 0
  sourceCopies : Nat := 0
  fresh : Nat := 0
  visits : Nat := 0
  calls : Nat := 0
  copies : Nat := 0
  classified : Nat := 0
  eagerRows : Nat := 0
  reads : Nat := 0
  eagerReads : Nat := 0
  scanned : Nat := 0
  deriving Repr, DecidableEq

/-- Setup excluded. Recompile the full current file after each accepted
patch in the eager control. Read the same cursors after every attempt. -/
def trial (n : Nat) (ps : List Patch) (ks : List Nat) : Option (Nat × Nat × Totals) := Id.run do
  let d : Source := ⟨none,List.replicate n useX⟩
  let mut s := Diagnostic.start d 2
  let mut live := eager d
  let mut w : Totals := {}
  for p in ps do
    let main := Group.adaptive.work s.state p
    let (a,b) := extra s p
    s := step s p
    let u := s.state.buffer.file.source
    let accepted := s.state.buffer.status == .accepted
    if accepted then live := eager u
    w := {w with
      sourceVisits := w.sourceVisits + main.visits
      sourceCalls := w.sourceCalls + main.calls
      sourceCopies := w.sourceCopies + main.copies
      fresh := w.fresh + main.fresh
      visits := w.visits + a.visits + b.visits
      calls := w.calls + a.calls + b.calls
      copies := w.copies + a.copies + b.copies
      classified := w.classified + a.fresh + b.fresh
      eagerRows := w.eagerRows + if accepted then u.rows.length else 0}
    for k in ks do
      let q := s.indexes.query k
      let r := search live k
      let t := scan u.scope.isSome k 2 u.rows
      unless q.answer == r.answer && q.answer == t.answer do return none
      w := {w with reads := w.reads + q.visits
                   eagerReads := w.eagerReads + r.visits
                   scanned := w.scanned + t.visits}
  return some (s.state.buffer.revision,
    s.indexes.absent.tree.nodes+s.indexes.present.tree.nodes,w)

def flips (n : Nat) :=
  (List.range n).map fun i => change i 0 1 (if i % 2 = 0 then "0" else "-")

def samples (n : Nat) :=
  [trial n (flips 8) [],trial n (flips 8) (List.replicate 8 2),
   trial n [change 0 0 1 "1"] (List.replicate 32 2),
   trial n [change 0 2 1 "S"] [2,3,2*n],
   trial n [Group.insert 2 n] [2,3,2*n],
   trial n [change 0 2 1 "?",change 1 0 1 "1"] [2]]

end StyleRepair.TextEdit.Window.Diagnostic
