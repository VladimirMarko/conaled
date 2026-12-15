import Applications.Incremental.Repack

/-! Local rotations on measured leaves. The existing count drives all
choices. In particular the ordered summary need not remember shape. -/
namespace Incremental.Cursor.Weight
open Tree
variable {A D : Type} {m : Layout A D} {a b : Tree A D}

def Close (x y : Nat) := 0 < x ∧ 0 < y ∧ x ≤ 3*y ∧ y ≤ 3*x

inductive Balanced (m : Layout A D) : Tree A D → Prop where
  | empty : Balanced m .empty
  | single (x : A) : Balanced m (single m x)
  | cat {a b : Tree A D} : Balanced m a → Balanced m b → Close a.info.count b.info.count →
      Balanced m (cat a b)

theorem Balanced.valid (h : Balanced m a) : Valid m a := by
  induction h with
  | empty => exact .empty
  | single x => exact .single x
  | cat _ _ _ l r => exact .cat l r

def rank (n : Nat) := Nat.log 2 (n ^ 3)

theorem rank_mono {i j : Nat} (h : i ≤ j) : rank i ≤ rank j :=
  Nat.log_mono_right (Nat.pow_le_pow_left h 3)

theorem rank_step {i n : Nat} (a : 0 < i) (h : 4*i ≤ 3*n) : rank i + 1 ≤ rank n := by
  have cube := Nat.pow_le_pow_left h 3
  rw [Nat.mul_pow, Nat.mul_pow] at cube
  have major : i^3 * 2 ≤ n^3 := by omega
  unfold rank
  apply Nat.le_log_of_pow_le (by decide)
  rw [Nat.pow_succ]
  exact Nat.le_trans (Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt
    (Nat.pow_pos a)))) major

theorem rank_le (n : Nat) : rank n ≤ 3 * Nat.clog 2 n := by
  have h := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) 3
  rw [← Nat.pow_mul, Nat.mul_comm (Nat.clog 2 n)] at h
  exact (Nat.log_le_clog 2 (n ^ 3)).trans (Nat.clog_le_of_le_pow h)

theorem Balanced.height_le (h : Balanced m a) : a.height ≤ rank a.info.count + 1 := by
  induction h with
  | empty | single => exact Nat.succ_le_succ (Nat.zero_le _)
  | @cat l r _ _ c il ir =>
    change max l.height r.height + 1 ≤ rank (l.info.count + r.info.count) + 1
    unfold Close at c
    have := rank_step c.1 (n := l.info.count + r.info.count) (by omega)
    have := rank_step c.2.1 (n := l.info.count + r.info.count) (by omega)
    omega

/-- In the reversed orientation the outer subtree is on the right. -/
def link (rev : Bool) (a b : Tree A D) := if rev then cat b a else cat a b

def fork (rev : Bool) : Tree A D → Option (Tree A D × Tree A D)
  | .node _ l r => some (if rev then (r,l) else (l,r))
  | _ => none

theorem Balanced.link (rev : Bool) (ha : Balanced m a) (hb : Balanced m b)
    (c : Close a.info.count b.info.count) : Balanced m (link rev a b) := by
  cases rev
  · exact .cat ha hb c
  · exact .cat hb ha ⟨c.2.1,c.1,c.2.2.2,c.2.2.1⟩

theorem Balanced.fork (rev : Bool) (ha : Balanced m a) (big : 1 < a.info.count) :
    ∃ l r, fork rev a = some (l,r) ∧ a = Weight.link rev l r ∧ Balanced m l ∧ Balanced m r ∧
      Close l.info.count r.info.count := by
  cases ha with
  | empty | single => contradiction
  | @cat l r hl hr c =>
    cases rev
    · exact ⟨l,r,rfl,rfl,hl,hr,c⟩
    · exact ⟨r,l,rfl,rfl,hr,hl,c.2.1,c.1,c.2.2.2,c.2.2.1⟩

@[simp] theorem count_link (rev : Bool) (a b : Tree A D) :
    (link rev a b).info.count = a.info.count + b.info.count := by
  cases rev
  · rfl
  · exact Nat.add_comm ..

def order (rev : Bool) (xs ys : List A) := if rev then ys ++ xs else xs ++ ys

@[simp] theorem items_link (rev : Bool) (a b : Tree A D) :
    (link rev a b).items = order rev a.items b.items := by cases rev <;> rfl

theorem order_assoc (rev : Bool) (xs ys zs : List A) :
    order rev (order rev xs ys) zs = order rev xs (order rev ys zs) := by
  cases rev <;> simp [order, List.append_assoc]

/-- Rebuild after joining the inner child to the smaller input.
Charge each new internal node, including its summary computation. -/
def repair (rev : Bool) (a t : Tree A D) : Tree A D × Nat :=
  if t.info.count ≤ 3*a.info.count then (link rev a t, 1)
  else match fork rev t with
  | none => (link rev a t, 1)
  | some (c,d) =>
    if c.info.count < 2*d.info.count then (link rev (link rev a c) d, 2)
    else match fork rev c with
    | none => (link rev a t, 1)
    | some (x,y) => (link rev (link rev a x) (link rev y d), 3)

/-- The previous sibling counts were a and b. The smaller input of
weight r was joined on the inside because the original root was heavy. -/
theorem repair_spec (rev : Bool) {t : Tree A D} {b r : Nat}
    (ha : Balanced m a) (ht : Balanced m t) (old : Close a.info.count b)
    (heavy : 3*r < a.info.count + b) (sum : t.info.count = b + r) :
    let z := repair rev a t
    Balanced m z.1 ∧ z.1.items = order rev a.items t.items ∧ z.2 ≤ 3 := by
  unfold Close at old
  unfold repair
  split
  · exact ⟨.link rev ha ht (by unfold Close; omega), items_link .., (by decide : 1 ≤ 3)⟩
  · rename_i excess
    obtain ⟨c,d,eq,rfl,hc,hd,cd⟩ := ht.fork rev (by omega)
    rw [eq]
    simp only [count_link] at sum excess
    unfold Close at cd
    dsimp only
    split
    · refine ⟨.link rev (.link rev ha hc (by unfold Close; omega)) hd ?_, ?_, (by decide : 2 ≤ 3)⟩
      · rw [count_link]; unfold Close; omega
      · simp only [items_link, order_assoc]
    · obtain ⟨x,y,hxy,rfl,hx,hy,xy⟩ := hc.fork rev (by omega)
      rw [hxy]
      unfold Close at xy
      simp only [count_link] at *
      refine ⟨.link rev (.link rev ha hx (by unfold Close; omega))
        (.link rev hy hd (by unfold Close; omega)) ?_, ?_, le_rfl⟩
      · rw [count_link, count_link]; unfold Close; omega
      · simp only [items_link, order_assoc]

end Incremental.Cursor.Weight
