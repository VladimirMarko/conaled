import Applications.Incremental.CursorEdits

namespace Incremental.Cursor.Tree

variable {A D : Type} {m : Layout A D}

/-- Find the row and its current start together, even if the row has no events. -/
def locate (t : Tree A D) (base i : Nat) : Search A :=
  match t with
  | .empty => ⟨none, 1⟩
  | .leaf x _ _ => ⟨if i = 0 then some (base, x) else none, 1⟩
  | .node _ l r =>
    if i < l.info.count then (l.locate base i).up
    else (r.locate (base + l.info.width) (i - l.info.count)).up

theorem locate_visits (t : Tree A D) (base i : Nat) :
    (t.locate base i).visits = t.path i := by
  induction t generalizing base i with
  | empty | leaf => rfl
  | node _ _ _ il ir =>
    simp only [locate, path]
    split <;> simp [Search.up, il, ir, Nat.add_comm]

theorem Valid.locate_eq {t : Tree A D} (h : Valid m t) (base i : Nat) :
    (t.locate base i).answer =
      t.items[i]?.map (fun x => (base + extent m (t.items.take i), x)) := by
  induction h generalizing base i with
  | empty => rfl
  | single => cases i <;> rfl
  | cat hl hr il ir =>
    rw [items_cat]
    simp only [Tree.cat, locate, hl.correct.count, hl.correct.width]
    split
    · rename_i hi
      rw [List.getElem?_append_left hi, List.take_append_of_le_length hi.le]
      exact il ..
    · rename_i hi
      have le := Nat.le_of_not_lt hi
      rw [List.getElem?_append_right le, List.take_append, List.take_of_length_le le,
        extent_append, ← Nat.add_assoc]
      exact ir ..

end Incremental.Cursor.Tree
