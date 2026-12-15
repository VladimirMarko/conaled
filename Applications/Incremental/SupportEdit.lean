import Applications.Incremental.KeySupport

namespace Incremental.Postings.Support
variable {A K : Type} [DecidableEq K] {m : Format A K}
  {s t : Tree K} {xs ys zs : List A}

def glue (l r : Tree K) :=
  if (info l).count = 0 then r
  else if (info r).count = 0 then l
  else Tree.branch (merge (info l) (info r)) l r

theorem Valid.glue (h : Valid m s xs) (g : Valid m t ys) :
    Valid m (Support.glue s t) (xs ++ ys) := by
  rw [Support.glue,h.count,g.count]
  split
  · rename_i e
    simpa only [List.eq_nil_of_length_eq_zero e,List.nil_append]
  split
  · rename_i e
    simpa only [List.eq_nil_of_length_eq_zero e,List.append_nil]
  exact h.branch g

def decorate {D : Type} (m : Format A K) : Cursor.Tree A D → Tree K
  | .empty => .empty
  | .leaf x _ _ => leaf m x
  | .node _ l r => glue (decorate m l) (decorate m r)

theorem valid_decorate {D : Type} (m : Format A K) (u : Cursor.Tree A D) :
    Valid m (decorate m u) u.items := by
  induction u with
  | empty => exact .empty
  | leaf x => exact .leaf x
  | node _ _ _ il ir => exact il.glue ir

def take (i : Nat) : Tree K → Tree K
  | .empty => .empty
  | .leaf w e => if i = 0 then .empty else .leaf w e
  | .branch c l r =>
    if i = 0 then .empty
    else if c.count ≤ i then .branch c l r
    else if i ≤ (info l).count then take i l
    else glue l (take (i - (info l).count) r)

def drop (i : Nat) : Tree K → Tree K
  | .empty => .empty
  | .leaf w e => if i = 0 then .leaf w e else .empty
  | .branch c l r =>
    if i = 0 then .branch c l r
    else if c.count ≤ i then .empty
    else if i < (info l).count then glue (drop i l) r
    else drop (i - (info l).count) r

theorem Valid.take (h : Valid m t xs) (i : Nat) : Valid m (Support.take i t) (xs.take i) := by
  induction h generalizing i with
  | empty => simp [Support.take,Valid.empty]
  | leaf x => cases i with
    | zero => exact Valid.empty (m := m)
    | succ => rw [List.take_succ_cons,List.take_nil]; exact Valid.leaf (m := m) x
  | @branch l r as bs hl hr il ir =>
    rw [Support.take]
    split
    · subst i; exact .empty
    split
    · rename_i e
      have full := hl.branch hr
      rw [List.take_of_length_le (full.count ▸ e)]
      exact full
    rw [hl.count]
    split
    · rename_i e; rw [List.take_append_of_le_length e]; exact il _
    · rename_i e
      rw [List.take_append,List.take_of_length_le (Nat.le_of_not_ge e)]
      exact hl.glue (ir _)

theorem Valid.drop (h : Valid m t xs) (i : Nat) : Valid m (Support.drop i t) (xs.drop i) := by
  induction h generalizing i with
  | empty => simp [Support.drop,Valid.empty]
  | leaf x => cases i with
    | zero => exact .leaf x
    | succ => rw [List.drop_succ_cons,List.drop_nil]; exact .empty
  | @branch l r as bs hl hr il ir =>
    rw [Support.drop]
    split
    · subst i; exact hl.branch hr
    split
    · rename_i e
      have full := hl.branch hr
      rw [List.drop_eq_nil_of_le (full.count ▸ e)]
      exact .empty
    rw [hl.count]
    split
    · rename_i e; rw [List.drop_append_of_le_length e.le]; exact (il _).glue hr
    · rename_i e
      rw [List.drop_append,List.drop_eq_nil_of_le (Nat.le_of_not_lt e),List.nil_append]
      exact ir _

/-- Row counts of the two survivors, and a prebuilt fragment. -/
def splice (old : Tree K) (before after : Nat) (fresh : Tree K) :=
  glue (take before old) (glue fresh (drop ((info old).count - after) old))

theorem Valid.splice {us : List A} (h : Valid m t (xs ++ (ys ++ zs))) (g : Valid m s us) :
    Valid m (Support.splice t xs.length zs.length s) (xs ++ (us ++ zs)) := by
  have a := h.take xs.length
  have b := h.drop ((info t).count - zs.length)
  rw [List.take_left] at a
  rw [Support.splice,h.count,← List.append_assoc,List.length_append,Nat.add_sub_cancel]
  rw [h.count,← List.append_assoc,List.length_append,Nat.add_sub_cancel,List.drop_left] at b
  exact a.glue (g.glue b)

end Incremental.Postings.Support
