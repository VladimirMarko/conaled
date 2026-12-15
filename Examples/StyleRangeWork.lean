import Examples.StyleRange

/-! Endpoint work only. The resulting file, assembly and role check
are unchanged, so they can be charged separately as before. -/
namespace StyleRepair.TextEdit.Window.RangeEdit
open Incremental.Cursor Weight Local

structure Cost where
  visits : Nat
  calls : Nat
  copies : Nat
  deriving Repr, DecidableEq

def Cost.le (x y : Cost) := x.visits ≤ y.visits ∧ x.calls ≤ y.calls ∧ x.copies ≤ y.copies

def single (a : Edge) : Cost := ⟨a.cut.visits,a.calls,a.cut.copies⟩

variable {f : File} {h : Balanced measure f.body.val} {i j : Nat}

def Ends.cost (z : Ends f h i j) : Cost :=
  let a := z.first.val
  let b := z.last.val
  ⟨a.cut.visits + b.cut.visits - z.saved,
    a.calls + (if z.reused then 0 else b.calls),
    a.cut.copies + (if z.reused then 0 else b.cut.copies)⟩

theorem Ends.le_full (z : Ends f h i j) (le : i ≤ j) :
    z.cost.le (ends f h .full i j le).cost := by
  have l := z.first.property
  have r := z.last.property
  simp only [Cost.le, cost, ends, Bool.false_eq_true, ite_false, Nat.sub_zero,
    l.visits, r.visits]
  have := l.calls
  have := r.calls
  have := l.copies
  have := r.copies
  split <;> omega

theorem equal_cost (f : File) (h : Balanced measure f.body.val) (i : Nat) :
    (ends f h .equal i i le_rfl).cost = single (edge f h i) := by
  simp [ends, Ends.cost, single]

theorem shared_cost (f : File) (h : Balanced measure f.body.val) (i : Nat) :
    (ends f h .shared i i le_rfl).cost = single (edge f h i) := by
  simp only [ends,joint]
  split
  · rename_i lo
    split
    · rename_i hi
      have eq := coincident (divide h _ hi).property.2
        (takeSpan h (i-2) (i-2) le_rfl hi).property.2
      simp only [Span.visits] at eq
      simp only [Ends.cost, inside, trim, single, edge, ite_eq_right (Nat.not_lt.mpr lo),
        dite_eq_left hi, Bool.false_eq_true, ite_false, eq.1, eq.2.1, eq.2.2]
    · rename_i ge
      simp [Ends.cost,separate,endpoint,lo,ge,single,edge,Nat.not_lt.mpr lo]
  · rename_i lt
    simp [Ends.cost,separate,endpoint,lt,single,edge,Nat.lt_of_not_ge lt]

def work (plan : Plan) (s : State) (p : Patch) : Cost :=
  if s.buffer.revision ≠ p.revision then ⟨0,0,0⟩
  else if p.edit.start + p.edit.count ≤ s.buffer.file.size then
    (ends s.buffer.file s.balanced plan p.edit.start
      (p.edit.start + p.edit.count) (Nat.le_add_right ..)).cost
  else ⟨0,0,0⟩

theorem work_le (plan : Plan) (s : State) (p : Patch) :
    (work plan s p).le (work .full s p) := by
  unfold work
  split_ifs <;> first | exact Ends.le_full .. | exact ⟨le_rfl,le_rfl,le_rfl⟩

theorem full_eq (s : State) (p : Patch) :
    let w := charge s p
    work .full s p = ⟨w.paths,w.splitCalls,w.copies⟩ := by
  simp only [work,charge]
  split
  · rfl
  split
  · split <;> rfl
  · rfl

theorem bound (plan : Plan) (s : State) (p : Patch) :
    let r := rank (rows s)
    let w := work plan s p
    w.visits ≤ 2*(r+1) ∧ w.calls ≤ 6*r ∧ w.copies ≤ 18*r := by
  have le := work_le plan s p
  rw [full_eq] at le
  have b := charge_bound s p
  exact ⟨le.1.trans b.paths,le.2.1.trans b.splitCalls,le.2.2.trans b.copies⟩

/-- The common root already saves a visit when both endpoints lie in
the measured body. At a header or EOF, the joint plan falls back to
separate one-sided searches. -/
theorem fewer (le : i ≤ j) (lo : 2 ≤ i) (hi : j-2 < f.body.val.info.width) :
    (ends f h .shared i j le).cost.visits < (ends f h .sides i j le).cost.visits := by
  let z := takeSpan h (i-2) (j-2) (Nat.sub_le_sub_right le _) hi
  let u := joint f h i j le
  let v := separate f h i j
  have same : u.first.val.cut.visits = v.first.val.cut.visits :=
    u.first.property.visits.trans v.first.property.visits.symm
  have same' : u.last.val.cut.visits = v.last.val.cut.visits :=
    u.last.property.visits.trans v.last.property.visits.symm
  have saved : u.saved = z.val.shared := by simp [u,joint,lo,hi,z]
  have enough : z.val.shared ≤ u.first.val.cut.visits := by
    simp only [u,joint,dite_eq_left lo,dite_eq_left hi,inside,trim]
    exact z.property.1.left
  have pos := z.property.1.positive
  change u.first.val.cut.visits + u.last.val.cut.visits - u.saved <
    v.first.val.cut.visits + v.last.val.cut.visits - 0
  omega

end StyleRepair.TextEdit.Window.RangeEdit
