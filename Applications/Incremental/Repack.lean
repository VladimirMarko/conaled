import Applications.Incremental.Partition
import Mathlib.Data.Nat.Log

/-! Reuse measured leaves in order. Re-pairing rebuilds the internal
summaries without reevaluating a surviving item's layout. -/
namespace Incremental.Cursor.Tree
variable {A D : Type}

theorem partition_cost (t : Tree A D) (k : Nat) (s : Split A D) (hs : t.partition k = some s) :
    s.left.height ≤ t.height ∧ s.right.height ≤ t.height ∧ s.copies < s.visits ∧
      s.visits ≤ t.height := by
  have cg (l r : Tree A D) : glueCost l r ≤ 1 ∧ (l.glue r).height ≤ max l.height r.height + 1 := by
    cases l <;> cases r <;> simp [glueCost, glue, cat, height]
  induction t generalizing s k with
  | empty => contradiction
  | leaf a w e =>
    simp only [partition] at hs
    split at hs
    · cases hs; simp [height]
    · contradiction
  | node _ l r il ir =>
    simp only [partition] at hs
    split at hs
    · obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hs
      have := il _ _ hp
      have := cg p.right r
      simp only [height]
      omega
    · obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hs
      have := ir _ _ hp
      have := cg l p.left
      simp only [height]
      omega

/-- A split as seen by a caller that can inspect the surviving items
and local offset but cannot observe either path. -/
def Split.view (s : Split A D) :=
  (s.left.items, s.item, s.offset, s.right.items)

private theorem same_cut (m : Layout A D) (l r L R : List A) (a b : A) (i j : Nat)
    (rows : l ++ a :: r = L ++ b :: R)
    (pos : extent m l + i = extent m L + j) (hi : i < m.width a) (hj : j < m.width b) :
    (l,a,i,r) = (L,b,j,R) := by
  induction l generalizing L with
  | nil =>
    cases L with
    | nil => simp [extent] at rows pos; simp [rows, pos]
    | cons x xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at rows
      rw [rows.1] at hi
      simp only [extent] at pos
      omega
  | cons x xs ih =>
    cases L with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at rows
      rw [← rows.1] at hj
      simp only [extent] at pos
      omega
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at rows
      obtain ⟨rfl, rows⟩ := rows
      simp only [extent, Nat.add_assoc, Nat.add_left_cancel_iff] at pos
      simpa using ih ys rows pos

/-- Layouts may cache unrelated events over differently balanced trees.
Ordered items and their widths determine the same covering cut. -/
theorem Covers.view_eq_of_width {E : Type} {m : Layout A D} {n : Layout A E}
    {t : Tree A D} {u : Tree A E} {k : Nat} {s : Split A D} {z : Split A E}
    (h : Covers m t k s) (g : Covers n u k z) (rows : t.items = u.items)
    (width : m.width = n.width) : s.view = z.view := by
  have ext (xs : List A) : extent m xs = extent n xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [extent,extent,width,ih]
  refine same_cut m _ _ _ _ _ _ _ _ (h.rows.symm.trans (rows.trans g.rows))
    ?_ h.inside ?_
  · rw [← h.position,ext,g.position]
  · rw [width]; exact g.inside

theorem Covers.view_eq {m : Layout A D} {t u : Tree A D} {k : Nat} {s z : Split A D}
    (h : Covers m t k s) (g : Covers m u k z) (rows : t.items = u.items) :
    s.view = z.view :=
  h.view_eq_of_width g rows rfl

end Incremental.Cursor.Tree

namespace Incremental.Cursor.Index
variable {A D : Type} {m : Layout A D}

def cachedLeaves (t : Tree A D) (h : Tree.Valid m t) (tail : List (Index m)) : List (Index m) :=
  match ht : t with
  | .empty => tail
  | .leaf .. => ⟨t, by rw [ht]; exact h⟩ :: tail
  | .node _ l r =>
    cachedLeaves l (by cases h; assumption) (cachedLeaves r (by cases h; assumption) tail)

theorem cachedLeaves_eq (t : Tree A D) (h : Tree.Valid m t) (tail : List (Index m)) :
    cachedLeaves t h tail = t.items.map one ++ tail := by
  induction h generalizing tail with
  | empty => rfl
  | single a => rfl
  | cat _ _ il ir =>
    simp only [Tree.cat, cachedLeaves, il, ir, Tree.items, List.map_append, List.append_assoc]

theorem height_append (a b : Index m) :
    (a.append b).val.height ≤ max a.val.height b.val.height + 1 := by
  change (a.val.glue b.val).height ≤ _
  cases a.val <;> cases b.val <;> simp [Tree.glue,Tree.cat,Tree.height]

theorem pair_bounds (xs : List (Index m)) (h : Nat) (ass : ∀ x ∈ xs, x.val.height ≤ h) :
    2 * (pairs xs).length ≤ xs.length + 1 ∧ ∀ x ∈ pairs xs, x.val.height ≤ h+1 := by
  induction xs using pairs.induct with
  | case1 x y xs ih =>
    simp only [List.forall_mem_cons] at ass
    obtain ⟨ha,hb⟩ := ih ass.2.2
    simp only [pairs, List.length_cons, List.forall_mem_cons]
    exact ⟨by omega, (height_append x y).trans (Nat.succ_le_succ (max_le ass.1 ass.2.1)), hb⟩
  | case2 xs eq =>
    rw [pairs]
    swap
    · exact eq
    cases xs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp at ass ⊢; omega
      | cons y xs => exact (eq x y xs rfl).elim

theorem merge_bound (fuel k h : Nat) (xs : List (Index m))
    (hf : xs.length ≤ fuel) (hk : xs.length ≤ 2^k) (hh : 1 ≤ h)
    (ass : ∀ x ∈ xs, x.val.height ≤ h) : (merge fuel xs).val.height ≤ h+k := by
  induction fuel generalizing xs h k with
  | zero =>
    have : xs = [] := by simpa using hf
    subst xs
    change 1 ≤ h+k
    omega
  | succ n ih =>
    match xs with
    | [] => change 1 ≤ h+k; omega
    | [x] => change x.val.height ≤ h+k; exact (ass x (by simp)).trans (by omega)
    | x::y::xs =>
      obtain ⟨ha,hb⟩ := pair_bounds _ _ ass
      simp only [List.length_cons] at hf hk ha
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [pow_succ] at hk
        rw [merge, show h+(k+1) = h+1+k by omega]
        exact ih k (h+1) _ (by omega) (by omega) (by omega) hb

def limit (n : Nat) := 1 + Nat.clog 2 n

theorem limit_step {n k : Nat} (h : n ≤ 2*k) : limit n ≤ limit k + 1 := by
  unfold limit
  rw [Nat.add_assoc]
  apply Nat.add_le_add_left
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_succ, Nat.mul_comm]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) k))

theorem height_build (xs : List A) :
    (build (m := m) xs).val.height ≤ limit xs.length := by
  refine merge_bound _ _ 1 _ ?_ ?_ (by decide) ?_
  · simp
  · rw [List.length_map]
    exact Nat.le_pow_clog (by decide) _
  · intro a h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact le_rfl

/-- Construct singleton indexes for new rows only, in front of a supplied tail. -/
def prepend (xs : List A) (tail : List (Index m)) :=
  xs.foldr (fun x acc => one x :: acc) tail

theorem prepend_eq (xs : List A) (tail : List (Index m)) :
    prepend xs tail = xs.map one ++ tail := by
  induction xs <;> simp_all [prepend]

def bulk (l : Index m) (xs : List A) (r : Index m) : Index m :=
  merge (l.val.info.count + xs.length + r.val.info.count)
    (cachedLeaves l.val l.property (prepend xs (cachedLeaves r.val r.property [])))

theorem bulk_eq (l : Index m) (xs : List A) (r : Index m) :
    bulk l xs r = build (l.rows ++ xs ++ r.rows) := by
  simp [bulk, build, cachedLeaves_eq, prepend_eq, l.property.correct.count,
    r.property.correct.count, rows, Nat.add_assoc]

def reshape (t : Index m) : Index m :=
  merge t.val.info.count (cachedLeaves t.val t.property [])

theorem reshape_eq (t : Index m) : t.reshape = build t.rows := by
  simp [reshape, build, cachedLeaves_eq, t.property.correct.count, rows]

theorem reshape_repack (t : Index m) : t.reshape = t.repack := by
  rw [reshape_eq, repack, collect_eq, List.append_nil]
  rfl

theorem reshape_cut (t : Index m) (k : Nat) (h : k < t.val.info.width) :
    t.reshape.val.info = t.val.info ∧
      ∃ s, t.reshape.val.partition k = some s ∧ s.view = (t.divide k h).val.view := by
  have rows : t.reshape.rows = t.rows := by rw [reshape_eq, rows_build]
  have eq := same_info rows
  obtain ⟨s,hs,c⟩ := t.reshape.property.partition k (by rw [eq]; exact h)
  exact ⟨eq, s, hs, c.view_eq (t.divide k h).property.1 rows⟩

end Incremental.Cursor.Index
