import Examples.StyleDirect
import Examples.StyleJoinWork

/-! Logical charges for the direct editor, including intermediate
trees that a later join may unpack. -/
namespace StyleRepair.TextEdit.Window.Direct
open Incremental.Cursor Weight Local

structure Work where
  visits : Nat := 0
  frames : Nat := 0
  fresh : Nat := 0
  internal : Nat := 0
  calls : Nat := 0
  copies : Nat := 0
  roles : Nat := 0
  deriving Repr, DecidableEq

def work (s : State) (p : Patch) : Work :=
  let f := s.buffer.file
  let e := p.edit
  if s.buffer.revision ≠ p.revision then {}
  else if e.start + e.count ≤ f.size then
    let x := plan f s.balanced e.start (e.start + e.count) (Nat.le_add_right ..)
    let z := x.val
    let w : Work := {visits := z.visits, frames := z.path.frames}
    match z.extract e.insert with
    | none => w
    | some d =>
      let u := plug z.path (build measure d.rows)
      let g := (x.property.install d).file
      {w with fresh := d.rows.length, internal := d.rows.length-1
              calls := u.calls, copies := u.copies
              roles := ((e.move s.buffer.selected).map fun k => (search g k).2).getD 0}
  else {}

structure Bounds (old new : Nat) (w : Work) : Prop where
  visits : w.visits ≤ 2*(rank old + 1)
  frames : w.frames ≤ w.visits + 1
  internal : w.internal = w.fresh - 1
  calls : w.calls ≤ w.frames * (1 + rank new)
  copies : w.copies ≤ 3*w.calls
  roles : w.roles ≤ rank new + 1

private theorem zero (i j : Nat) : Bounds i j {} :=
  ⟨Nat.zero_le _,Nat.zero_le _,rfl,Nat.zero_le _,le_rfl,Nat.zero_le _⟩

theorem bound (s : State) (p : Patch) :
    Bounds (rows s) (rows (step s p)) (work s p) := by
  simp only [work, step, stepWith, parse]
  split
  · apply zero
  by_cases good : p.edit.start + p.edit.count ≤ s.buffer.file.size
  case neg => simp only [ite_eq_right good]; apply zero
  simp only [ite_eq_left good]
  let x := plan s.buffer.file s.balanced p.edit.start (p.edit.start+p.edit.count)
    (Nat.le_add_right ..)
  have visits : x.val.visits ≤ 2*(rank (rows s) + 1) := by
    rw [Nat.two_mul]
    exact x.property.visits.trans (Nat.add_le_add (edge_bound s _).1 (edge_bound s _).1)
  cases hit : x.val.extract p.edit.insert with
  | none =>
    exact ⟨visits,x.property.frames,rfl,Nat.zero_le _,le_rfl,Nat.zero_le _⟩
  | some d =>
    have z := (x.property.fits.plug_spec (build_spec measure d.rows).1).1
    refine ⟨visits,x.property.frames,rfl,z.calls,z.copies,?_⟩
    dsimp only [rows, Option.map_some]
    cases p.edit.move s.buffer.selected with
    | none => exact Nat.zero_le _
    | some k => exact (search_eq _ k).2.trans z.balanced.height_le

end StyleRepair.TextEdit.Window.Direct
