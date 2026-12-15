import Examples.StyleDiagnosticEdit

/-! Compare materializing entries, scanning source on demand and
retaining the two diagnostic roots. Work observers are off the edit path. -/
namespace StyleRepair.TextEdit.Window.Diagnostic
open Incremental.Cursor Weight Local Direct

def eager (d : Source) :=
  build Linked.Cursor.layout (d.rows.map (Linked.build d.scope))

theorem eager_eq (d : Source) (k : Nat) :
    (search (eager d) k).answer = first k (Linked.rebuild d.doc).issues := by
  have v := build_spec Linked.Cursor.layout (d.rows.map (Linked.build d.scope))
  rw [eager,(search_eq v.1 k).1,v.2.1,issues,flat_eq]

/-- Count lines examined from the beginning of the source list. -/
def scan (b : Bool) (k : Nat) : Nat → List Line → Tree.Search Problem
  | _, [] => ⟨none,0⟩
  | n, x :: xs =>
    match first k ((events b x).map (n, ·)) with
    | some p => ⟨some p,1⟩
    | none => (scan b k (n + measure.width x) xs).up

theorem scan_eq (d : Source) (k : Nat) :
    (scan d.scope.isSome k 2 d.rows).answer = first k (Linked.rebuild d.doc).issues := by
  rw [issues]
  generalize d.rows = ls
  generalize 2 = n
  induction ls generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [scan,flat]
    simp only [first,layout,List.find?_append] at ih ⊢
    split
    · next h => rw [h]; rfl
    · next h => rw [h]; exact ih _

structure Cost where
  visits : Nat := 0
  frames : Nat := 0
  fresh : Nat := 0
  internal : Nat := 0
  calls : Nat := 0
  copies : Nat := 0
  deriving Repr, DecidableEq

def cost (b : Bool) (r : Route) (ls : List Line) :=
  let z := insert b r ls
  Cost.mk r.visits r.path.frames ls.length (ls.length-1) z.calls z.copies

structure Bounds (h n : Nat) (w : Cost) : Prop where
  visits : w.visits ≤ h+h
  frames : w.frames ≤ w.visits + 1
  internal : w.internal = w.fresh - 1
  calls : w.calls ≤ groupLimit w.frames n
  copies : w.copies ≤ 3*w.calls

theorem Valid.cost {b : Bool} {r : Route} {xs ys : List Line} {h : Nat}
    (v : Valid b xs ys h r) (ls : List Line) :
    Bounds h (xs ++ ls ++ ys).length (Diagnostic.cost b r ls) := by
  have z := v.insert ls
  have c := z.calls
  rw [z.balanced.valid.correct.count,z.items] at c
  exact ⟨v.visits,v.frames,rfl,c,z.copies⟩

def extra (s : Session) (p : Patch) : Cost × Cost :=
  let f := s.state.buffer.file
  let e := p.edit
  if s.state.buffer.revision ≠ p.revision then ({},{})
  else if e.start + e.count ≤ f.size then
    let x := Direct.plan f s.state.balanced e.start (e.start+e.count) (Nat.le_add_right ..)
    match x.val.extract e.insert with
    | none => ({},{})
    | some d =>
      let side := fun {b} (c : Cache b f) =>
        cost b (route s.state.balanced c e.start (e.start+e.count) (Nat.le_add_right ..)).val d.rows
      (side s.indexes.absent,side s.indexes.present)
  else ({},{})

private theorem zero (h n : Nat) : Bounds h n {} :=
  ⟨Nat.zero_le _,Nat.zero_le _,rfl,Nat.zero_le _,le_rfl⟩

theorem extra_bound (s : Session) (p : Patch) :
    let n := rows (step s p).state
    Bounds s.indexes.absent.tree.height n (extra s p).1 ∧
    Bounds s.indexes.present.tree.height n (extra s p).2 := by
  simp only [step,extra]
  split
  · exact ⟨zero ..,zero ..⟩
  split
  · split <;> rename_i hit <;> rw [hit]
    · exact ⟨zero ..,zero ..⟩
    · rename_i d
      let e := p.edit
      let x := Direct.plan s.state.buffer.file s.state.balanced e.start (e.start+e.count)
        (Nat.le_add_right ..)
      have z := Group.adaptive.spec x.property d.rows
      have n := z.balanced.valid.correct.count
      rw [z.items] at n
      unfold rows
      dsimp only [Ready.installWith]
      rw [n]
      exact ⟨(route _ _ _ _ _).property.cost _,(route _ _ _ _ _).property.cost _⟩
  · exact ⟨zero ..,zero ..⟩

end StyleRepair.TextEdit.Window.Diagnostic
