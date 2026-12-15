import Applications.Incremental.Weight

/-! Join two measured trees across an arbitrary weight gap. -/
namespace Incremental.Cursor.Weight
open Tree
variable {A D : Type} {m : Layout A D} {a b : Tree A D}

structure Result (A D : Type) where
  tree : Tree A D
  calls : Nat
  copies : Nat

/-- Descend the inner spine of the first argument. Fuel is supplied
by its cached count. No height computation is needed. -/
def descend (rev : Bool) (b : Tree A D) : Nat → Tree A D → Result A D
  | 0, a => ⟨link rev a b, 1, 1⟩
  | n+1, a =>
    if a.info.count ≤ 3*b.info.count then ⟨link rev a b, 1, 1⟩
    else match fork rev a with
    | none => ⟨link rev a b, 1, 1⟩
    | some (l,r) =>
      let t := descend rev b n r
      let z := repair rev l t.tree
      ⟨z.1,t.calls + 1,t.copies + z.2⟩

theorem count_order {t : Tree A D} (rev : Bool) (ha : Balanced m a) (hb : Balanced m b)
    (ht : Balanced m t) (eq : t.items = order rev a.items b.items) :
    t.info.count = a.info.count + b.info.count := by
  rw [ht.valid.correct.count, eq, ha.valid.correct.count, hb.valid.correct.count]
  cases rev <;> simp [order, Nat.add_comm]

theorem descend_spec (rev : Bool) (n : Nat) (ha : Balanced m a) (hb : Balanced m b)
    (pa : 0 < a.info.count) (pb : 0 < b.info.count)
    (bound : b.info.count ≤ 3*a.info.count) (fuel : a.info.count ≤ n) :
    let t := descend rev b n a
    Balanced m t.tree ∧ t.tree.items = order rev a.items b.items ∧
      t.copies ≤ 3*t.calls ∧
      t.calls + rank b.info.count ≤ 1 + rank (max a.info.count b.info.count) := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [descend]
    split
    · exact ⟨.link rev ha hb ⟨pa,pb,by assumption,bound⟩, items_link ..,
        (by decide : 1 ≤ 3*1), Nat.add_le_add_left (rank_mono (le_max_right ..)) _⟩
    · rename_i heavy
      obtain ⟨l,r,hf,rfl,hl,hr,c⟩ := ha.fork rev (by omega)
      rw [hf]
      simp only [count_link] at heavy fuel
      unfold Close at c
      obtain ⟨ht,eq,copies,calls⟩ := ih hr c.2.1 (by omega) (by omega)
      have sum := count_order rev hr hb ht eq
      obtain ⟨hz,rows,cost⟩ := repair_spec rev hl ht c (by omega) sum
      have step := rank_step (i := max r.info.count b.info.count)
        (n := l.info.count + r.info.count) (by omega) (by omega)
      dsimp only
      refine ⟨hz, ?_, by omega, ?_⟩
      · rw [rows, eq, items_link, order_assoc]
      · rw [count_link, max_eq_left (by omega)]
        omega

def join (a b : Tree A D) : Result A D :=
  if a.info.count = 0 then ⟨b,1,0⟩
  else if b.info.count = 0 then ⟨a,1,0⟩
  else if a.info.count ≤ 3*b.info.count ∧ b.info.count ≤ 3*a.info.count then
    ⟨cat a b,1,1⟩
  else if b.info.count < a.info.count then descend false b a.info.count a
  else descend true a b.info.count b

structure Joined (m : Layout A D) (a b : Tree A D) (t : Result A D) : Prop where
  balanced : Balanced m t.tree
  rows : t.tree.items = a.items ++ b.items
  copies : t.copies ≤ 3*t.calls
  calls : t.calls + rank (min a.info.count b.info.count) ≤
    1 + rank (max a.info.count b.info.count)
  direct : a.info.count ≤ 3*b.info.count → b.info.count ≤ 3*a.info.count → t.calls = 1

theorem join_spec (ha : Balanced m a) (hb : Balanced m b) : Joined m a b (join a b) := by
  unfold join
  have le := rank_mono (show min a.info.count b.info.count ≤ max a.info.count b.info.count by omega)
  split
  · rename_i h
    rw [ha.valid.correct.count] at h
    exact ⟨hb, by simp [List.eq_nil_of_length_eq_zero h], Nat.zero_le _,
      Nat.add_le_add_left le _, fun _ _ => rfl⟩
  split
  · rename_i h
    rw [hb.valid.correct.count] at h
    exact ⟨ha, by simp [List.eq_nil_of_length_eq_zero h], Nat.zero_le _,
      Nat.add_le_add_left le _, fun _ _ => rfl⟩
  split
  · exact ⟨.cat ha hb (by unfold Close; omega),rfl,(by decide : 1 ≤ 3*1),
      Nat.add_le_add_left le _, fun _ _ => rfl⟩
  split
  · obtain ⟨ht,eq,cp,cl⟩ := descend_spec false _ ha hb (by omega) (by omega) (by omega) le_rfl
    exact ⟨ht,eq,cp,by rwa [min_eq_right (by omega)],by omega⟩
  · obtain ⟨ht,eq,cp,cl⟩ := descend_spec true _ hb ha (by omega) (by omega) (by omega) le_rfl
    exact ⟨ht,eq,cp,by rwa [min_eq_left (by omega), max_comm],by omega⟩

variable {t : Result A D}

theorem Joined.count (h : Joined m a b t) (ha : Balanced m a) (hb : Balanced m b) :
    t.tree.info.count = a.info.count + b.info.count :=
  count_order false ha hb h.balanced h.rows

theorem Joined.left (h : Joined m a b t) (small : a.info.count ≤ 3*b.info.count) :
    t.calls + rank a.info.count ≤ 1 + rank (a.info.count + b.info.count) := by
  by_cases le : a.info.count ≤ b.info.count
  · have calls := h.calls
    rw [min_eq_left le, max_eq_right le] at calls
    exact calls.trans (Nat.add_le_add_left (rank_mono (by omega)) _)
  · rw [h.direct small (by omega)]
    exact Nat.add_le_add_left (rank_mono (by omega)) _

theorem Joined.right (h : Joined m a b t) (small : b.info.count ≤ 3*a.info.count) :
    t.calls + rank b.info.count ≤ 1 + rank (a.info.count + b.info.count) := by
  by_cases le : b.info.count ≤ a.info.count
  · have calls := h.calls
    rw [min_eq_right le, max_eq_left le] at calls
    exact calls.trans (Nat.add_le_add_left (rank_mono (by omega)) _)
  · rw [h.direct (by omega) small]
    exact Nat.add_le_add_left (rank_mono (by omega)) _

theorem Joined.info (h : Joined m a b t) (ha : Balanced m a) (hb : Balanced m b) :
    t.tree.info = a.info.join b.info :=
  Index.same_info (l := ⟨_,h.balanced.valid⟩) (r := ⟨_,.cat ha.valid hb.valid⟩) h.rows

end Incremental.Cursor.Weight
