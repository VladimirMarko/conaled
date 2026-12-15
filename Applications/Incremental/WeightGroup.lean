import Applications.Incremental.WeightPath

/-! Reconstruct the two sides before either sees the new fragment.
The accumulated siblings on each side can pay for the next join
by the increase in their own rank. -/
namespace Incremental.Cursor.Weight
variable {A D : Type} {m : Layout A D} {p : Path A D} {xs ys : List A}

def Path.mass : Path A D → Nat
  | .hole => 0
  | .left a p => a.info.count + p.mass
  | .right p b => p.mass + b.info.count
  | .compose p q => p.mass + q.mass

def Path.Light : Path A D → Prop
  | .hole => True
  | .left a p => p.Light ∧ p.mass ≤ 3*a.info.count
  | .right p b => p.Light ∧ p.mass ≤ 3*b.info.count
  | .compose p q => p.Light ∧ q.Light

structure Sides (A D : Type) where
  left : Tree A D
  right : Tree A D
  calls : Nat
  copies : Nat

def separate : Path A D → Sides A D
  | .hole => ⟨.empty,.empty,0,0⟩
  | .left a p =>
    let u := separate p
    let z := join a u.left
    ⟨z.tree,u.right,u.calls+z.calls,u.copies+z.copies⟩
  | .right p b =>
    let u := separate p
    let z := join u.right b
    ⟨u.left,z.tree,u.calls+z.calls,u.copies+z.copies⟩
  | .compose p q =>
    let u := separate p
    let v := separate q
    ⟨u.left,v.right,u.calls+v.calls,u.copies+v.copies⟩

structure Grouped (m : Layout A D) (p : Path A D) (xs ys : List A) (u : Sides A D) : Prop where
  left : Balanced m u.left
  right : Balanced m u.right
  before : u.left.items = xs
  after : u.right.items = ys
  count : u.left.info.count + u.right.info.count = p.mass
  calls : u.calls ≤ p.frames + rank u.left.info.count + rank u.right.info.count
  copies : u.copies ≤ 3*u.calls

theorem Fits.separate (h : Fits m p xs ys) (light : p.Light) :
    Grouped m p xs ys (Weight.separate p) := by
  induction h with
  | hole => exact ⟨.empty,.empty,rfl,rfl,rfl,Nat.zero_le _,le_rfl⟩
  | @left a p xs ys ha _ ih =>
    have u := ih light.1
    have j := join_spec ha u.left
    have cnt := u.count
    have cost := j.right (le_trans (Nat.le_add_right ..) (cnt.le.trans light.2))
    have calls := u.calls
    have cp := u.copies
    have jc := j.copies
    refine ⟨j.balanced,u.right,j.rows.trans (by rw [u.before]),u.after,?_,?_,?_⟩ <;>
      simp only [Weight.separate,Path.mass,Path.frames,j.count ha u.left] <;> omega
  | @right b p xs ys _ hb ih =>
    have u := ih light.1
    have j := join_spec u.right hb
    have cnt := u.count
    have cost := j.left (le_trans (Nat.le_add_left ..) (cnt.le.trans light.2))
    have calls := u.calls
    have cp := u.copies
    have jc := j.copies
    refine ⟨u.left,j.balanced,u.before,j.rows.trans (by rw [u.after]),?_,?_,?_⟩ <;>
      simp only [Weight.separate,Path.mass,Path.frames,j.count u.right hb] <;> omega
  | compose _ _ il ir =>
    have l := il light.1
    have r := ir light.2
    have z := l.right.valid.correct.count.trans (congrArg List.length l.after)
    have w := r.left.valid.correct.count.trans (congrArg List.length r.before)
    have cl := l.calls
    have cr := r.calls
    have nl := l.count
    have nr := r.count
    have pl := l.copies
    have pr := r.copies
    simp only [z,w,List.length_nil,show rank 0 = 0 by decide] at cl cr nl nr
    refine ⟨l.left,r.right,l.before,r.after,?_,?_,?_⟩ <;>
      simp only [Weight.separate,Path.mass,Path.frames] <;> omega

def grouped (p : Path A D) (t : Tree A D) : Result A D :=
  let u := separate p
  let x := join u.left t
  let y := join x.tree u.right
  ⟨y.tree,u.calls+x.calls+y.calls,u.copies+x.copies+y.copies⟩

def groupLimit (frames size : Nat) := frames + 2 + 4 * rank size

structure Replaced (m : Layout A D) (p : Path A D) (limit : Nat → Nat → Nat)
    (rows : List A) (z : Result A D) : Prop where
  balanced : Balanced m z.tree
  items : z.tree.items = rows
  calls : z.calls ≤ limit p.frames z.tree.info.count
  copies : z.copies ≤ 3*z.calls

theorem Fits.grouped (h : Fits m p xs ys) (light : p.Light)
    {t : Tree A D} (ht : Balanced m t) :
    Replaced m p groupLimit (xs ++ t.items ++ ys) (Weight.grouped p t) := by
  have u := h.separate light
  have l := join_spec u.left ht
  have r := join_spec l.balanced u.right
  refine ⟨r.balanced,?_,?_,?_⟩
  · simp only [Weight.grouped,r.rows,l.rows,u.before,u.after]
  · have a := l.count u.left ht
    have b := r.count l.balanced u.right
    let n := (join (join (Weight.separate p).left t).tree (Weight.separate p).right).tree.info.count
    have := rank_mono (show (Weight.separate p).left.info.count ≤ n by unfold n; omega)
    have := rank_mono (show (Weight.separate p).right.info.count ≤ n by unfold n; omega)
    have := rank_mono (show max (Weight.separate p).left.info.count t.info.count ≤ n by unfold n; omega)
    have := rank_mono (show max (join (Weight.separate p).left t).tree.info.count
      (Weight.separate p).right.info.count ≤ n by unfold n; omega)
    have := u.calls
    have := l.calls
    have := r.calls
    simp only [Weight.grouped,groupLimit,n] at *
    omega
  · have := u.copies
    have := l.copies
    have := r.copies
    simp only [Weight.grouped]
    omega

/-- If one extra leaf broke the weight inequality, the inner child
already fits. The other child took at least one leaf. -/
private theorem descend_extra {a b : Tree A D} (rev : Bool) (ha : Balanced m a)
    (nonempty : b.info.count ≠ 0) (small : a.info.count ≤ 3*b.info.count + 1) (fuel : Nat) :
    (descend rev b fuel a).calls ≤ 2 := by
  cases fuel with
  | zero => exact Nat.le_succ _
  | succ n =>
    rw [descend]
    split
    · exact Nat.le_succ _
    · rename_i big
      obtain ⟨l,r,hit,eq,_,_,c⟩ := ha.fork rev (by omega)
      rw [eq,count_link] at small
      have ok : r.info.count ≤ 3*b.info.count := by have := c.1; omega
      rw [hit]
      cases n <;> simp [descend,ok]

theorem join_extra {a b : Tree A D} (ha : Balanced m a) (hb : Balanced m b)
    (l : a.info.count ≤ 3*b.info.count + 1) (r : b.info.count ≤ 3*a.info.count + 1) :
    (join a b).calls ≤ 2 := by
  unfold join
  split_ifs
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact descend_extra false ha (by assumption) l _
  · exact descend_extra true hb (by assumption) r _

theorem Focus.extra {old t : Tree A D} (one : Focus m p old)
    (h : Fits m p xs ys) (ht : Balanced m t) (two : t.info.count = 2) :
    (plug p t).tree.info.count = old.info.count + 1 ∧ (plug p t).calls ≤ 2*p.frames := by
  induction one generalizing xs ys with
  | leaf => exact ⟨two,le_rfl⟩
  | @left a b p _ c ih =>
    cases h with
    | left ha inner =>
      obtain ⟨cnt,calls⟩ := ih inner
      have u := (inner.plug_spec ht).1.balanced
      unfold Close at c
      have := join_extra ha u (by omega) (by omega)
      change _ = a.info.count + b.info.count + 1 ∧ _
      simp only [plug,plus,Path.frames,(join_spec ha u).count ha u]
      omega
  | @right a b p _ c ih =>
    cases h with
    | right inner hb =>
      obtain ⟨cnt,calls⟩ := ih inner
      have u := (inner.plug_spec ht).1.balanced
      unfold Close at c
      have := join_extra u hb (by omega) (by omega)
      change _ = a.info.count + b.info.count + 1 ∧ _
      simp only [plug,plus,Path.frames,(join_spec u hb).count u hb]
      omega

end Incremental.Cursor.Weight
