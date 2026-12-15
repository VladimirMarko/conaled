import Examples.StyleJoin

/-! Charge the two splits including discarded sides, two final
joins, fresh fragment and role search. No whole-tree size traversal. -/
namespace StyleRepair.TextEdit.Window.Local
open Incremental.Cursor Weight

def rows (s : State) := s.buffer.file.body.val.info.count

theorem search_bound (s : State) (k : Nat) :
    (search s.buffer.file k).2 ≤ rank (rows s) + 1 :=
  (search_eq _ _).2.trans s.balanced.height_le

theorem edge_bound (s : State) (k : Nat) :
    let x := edge s.buffer.file s.balanced k
    let r := rank (rows s)
    x.cut.visits ≤ r + 1 ∧ x.calls ≤ 3*r ∧ x.cut.copies ≤ 9*r := by
  unfold edge
  dsimp only
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  split
  · rename_i ok
    exact (divide s.balanced _ ok).property.1.cost s.balanced
  · exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

def assembly (a b : Edge) (d : Source) :=
  let p := join a.cut.left.val (build measure d.rows)
  let q := join p.tree b.cut.right.val
  (p.calls + q.calls,p.copies + q.copies)

theorem assembly_bound (a b : Edge) (d : Source) :
    let r := rank (combine a b d).file.body.val.info.count
    (assembly a b d).1 ≤ 2*(1+r) ∧ (assembly a b d).2 ≤ 6*(1+r) := by
  have h := (build_spec measure d.rows).1
  have p := join_spec a.left h
  have q := join_spec p.balanced b.right
  have mp := p.count a.left h
  have mq := q.count p.balanced b.right
  have bound {u v t : Tree Line Unit} {z : Result Line Unit}
      (j : Joined measure u v z) (le : u.info.count + v.info.count ≤ t.info.count) :
      z.calls ≤ 1 + rank t.info.count := by
    have := rank_mono (show max u.info.count v.info.count ≤ t.info.count by omega)
    have := j.calls
    omega
  have z := bound q mq.symm.le
  have y := bound (t := (combine a b d).file.body.val) p
    (mp.symm.le.trans ((Nat.le_add_right _ _).trans mq.symm.le))
  have pc := p.copies
  have qc := q.copies
  dsimp only [combine, assembly] at *
  omega

structure Charge where
  paths : Nat := 0
  splitCalls : Nat := 0
  copies : Nat := 0
  fresh : Nat := 0
  internal : Nat := 0
  finalCalls : Nat := 0
  joins : Nat := 0
  roles : Nat := 0
  deriving Repr, DecidableEq

def cutsCharge (a b : Edge) : Charge :=
  { paths := a.cut.visits + b.cut.visits
    splitCalls := a.calls + b.calls
    copies := a.cut.copies + b.cut.copies }

def charge (s : State) (p : Patch) : Charge :=
  let e := p.edit
  let f := s.buffer.file
  if s.buffer.revision ≠ p.revision then {}
  else if e.start + e.count ≤ f.size then
    let a := edge f s.balanced e.start
    let b := edge f s.balanced (e.start + e.count)
    let w := cutsCharge a b
    match extract a.cut b.cut e.insert with
    | none => w
    | some d =>
      let g := (combine a b d).file
      let cost := assembly a b d
      { w with
        fresh := d.rows.length, internal := d.rows.length - 1
        finalCalls := cost.1, joins := cost.2
        roles := ((e.move s.buffer.selected).map fun k => (search g k).2).getD 0 }
  else {}

structure Bounded (old new : Nat) (w : Charge) : Prop where
  paths : w.paths ≤ 2*(rank old + 1)
  splitCalls : w.splitCalls ≤ 6*rank old
  copies : w.copies ≤ 18*rank old
  internal : w.internal = w.fresh - 1
  finalCalls : w.finalCalls ≤ 2*(1 + rank new)
  joins : w.joins ≤ 6*(1 + rank new)
  roles : w.roles ≤ rank new + 1

private theorem zero (i j : Nat) : Bounded i j {} :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem charge_bound (s : State) (p : Patch) :
    Bounded (rows s) (rows (step s p)) (charge s p) := by
  simp only [charge, step, stepWith, parse]
  split
  · apply zero
  by_cases good : p.edit.start + p.edit.count ≤ s.buffer.file.size
  case neg => simp only [ite_eq_right good]; apply zero
  simp only [ite_eq_left good]
  let a := edge s.buffer.file s.balanced p.edit.start
  let b := edge s.buffer.file s.balanced (p.edit.start + p.edit.count)
  have ha := edge_bound s p.edit.start
  have hb := edge_bound s (p.edit.start + p.edit.count)
  have ab : (cutsCharge a b).paths ≤ 2*(rank (rows s) + 1) ∧
      (cutsCharge a b).splitCalls ≤ 6*rank (rows s) ∧
      (cutsCharge a b).copies ≤ 18*rank (rows s) := by
    dsimp only [cutsCharge,a,b] at *
    omega
  cases h : extract a.cut b.cut p.edit.insert with
  | none =>
    exact ⟨ab.1,ab.2.1,ab.2.2,rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | some d =>
    have work := assembly_bound a b d
    refine ⟨ab.1,ab.2.1,ab.2.2,rfl,work.1,work.2,?_⟩
    dsimp only [rows, Option.map_some]
    cases p.edit.move s.buffer.selected with
    | none => exact Nat.zero_le _
    | some k => exact (search_eq _ k).2.trans (combine a b d).balanced.height_le

end StyleRepair.TextEdit.Window.Local
