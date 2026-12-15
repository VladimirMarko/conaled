import Examples.StyleDiagnostic

/-! A second layout can have different rotations. Locate the same
surviving rows without rendering the boundary lines again. -/
namespace StyleRepair.TextEdit.Window.Diagnostic
open Incremental.Cursor Weight Local

structure Route where
  path : Path Line Problem
  visits : Nat

structure Valid (b : Bool) (xs ys : List Line) (height : Nat) (r : Route) : Prop where
  fits : Fits (layout b) r.path xs ys
  light : r.path.Light
  frames : r.path.frames ≤ r.visits + 1
  visits : r.visits ≤ height + height

variable {b : Bool} {f : File} (h : Balanced measure f.body.val) (c : Cache b f)

private theorem agreement (i : Nat) (hi : i < f.body.val.info.width) :
    let p := (divide c.balanced i (c.width.symm ▸ hi)).val
    let q := (divide h i hi).val
    p.left.items = q.left.items ∧ p.right.items = q.right.items := by
  have eq := (divide c.balanced i (c.width.symm ▸ hi)).property.1.covers.view_eq_of_width
    (divide h i hi).property.1.covers c.rows rfl
  simp only [Tree.Split.view,Prod.mk.injEq] at eq
  exact ⟨eq.1,eq.2.2.2⟩

def route (i j : Nat) (le : i ≤ j) :
    { r // Valid b (edge f h i).cut.left.rows (edge f h j).cut.right.rows c.tree.height r } :=
  if lo : i < 2 then
    if hi : j < 2 then
      ⟨⟨.right .hole c.tree,0⟩,by
        simp only [edge,lo,hi,ite_true]
        refine ⟨?_,⟨trivial,Nat.zero_le _⟩,le_rfl,Nat.zero_le _⟩
        rw [← c.rows]
        exact .right .hole c.balanced⟩
    else if hj : j-2 < f.body.val.info.width then
      let ok : j-2 < c.tree.info.width := c.width.symm ▸ hj
      let z := gather .suffixRows c.balanced (j-2) ok
      ⟨⟨z.val.path,z.val.visits⟩,by
        simp only [edge,lo,hi,hj,ite_true,ite_false,dite_true]
        refine ⟨?_,z.property.light,z.property.frames.le.trans (Nat.le_succ _),?_⟩
        · simp only [Index.rows,← (agreement h c _ hj).2]
          exact z.property.outside
        · rw [z.property.visits]
          exact (divide c.balanced _ ok).property.1.covers.cost.trans (Nat.le_add_right ..)⟩
    else
      ⟨⟨.hole,0⟩,by
        simp only [edge,lo,hi,hj,ite_true,ite_false,dite_false]
        exact ⟨.hole,trivial,Nat.zero_le _,Nat.zero_le _⟩⟩
  else
    have hi : ¬j < 2 := by omega
    if hj : j-2 < f.body.val.info.width then
      let ok : j-2 < c.tree.info.width := c.width.symm ▸ hj
      have lt := Nat.sub_le_sub_right le 2
      let z := collectRange c.balanced (i-2) (j-2) lt ok
      ⟨⟨z.val.path,z.val.visits⟩,by
        simp only [edge,lo,hi,hj,lt.trans_lt hj,ite_false,dite_true]
        refine ⟨?_,z.property.light,z.property.frames.le.trans (Nat.le_succ _),?_⟩
        · simp only [Index.rows,← (agreement h c _ hj).2,← (agreement h c _ (lt.trans_lt hj)).1]
          exact z.property.fits
        · exact z.property.visits.le.trans (Nat.add_le_add
            (divide c.balanced _ (lt.trans_lt ok)).property.1.covers.cost
            (divide c.balanced _ ok).property.1.covers.cost)⟩
    else if li : i-2 < f.body.val.info.width then
      let ok : i-2 < c.tree.info.width := c.width.symm ▸ li
      let z := gather .prefixRows c.balanced (i-2) ok
      ⟨⟨z.val.path,z.val.visits⟩,by
        simp only [edge,lo,hi,hj,li,ite_false,dite_true,dite_false]
        refine ⟨?_,z.property.light,z.property.frames.le.trans (Nat.le_succ _),?_⟩
        · simp only [Index.rows,← (agreement h c _ li).1]
          exact z.property.outside
        · rw [z.property.visits]
          exact (divide c.balanced _ ok).property.1.covers.cost.trans (Nat.le_add_right ..)⟩
    else
      ⟨⟨.left c.tree .hole,0⟩,by
        simp only [edge,lo,hi,hj,li,ite_false,dite_false]
        refine ⟨?_,⟨trivial,Nat.zero_le _⟩,le_rfl,Nat.zero_le _⟩
        rw [← c.rows]
        simpa [Index.rows,Index.nil,Tree.items] using Fits.left c.balanced Fits.hole⟩

end StyleRepair.TextEdit.Window.Diagnostic
