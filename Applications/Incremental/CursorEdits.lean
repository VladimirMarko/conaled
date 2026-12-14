import Applications.Incremental.Cursor

namespace Incremental.Cursor
variable {A D : Type} {m : Layout A D}

namespace Tree

/-- Drop an empty child after deletion. -/
def glue : Tree A D → Tree A D → Tree A D
  | .empty, r => r
  | l, .empty => l
  | l, r => cat l r

@[simp] theorem items_glue (l r : Tree A D) : (glue l r).items = l.items ++ r.items := by
  cases l <;> cases r <;> simp [glue, items, cat]

theorem Valid.glue {l r : Tree A D} (hl : Valid m l) (hr : Valid m r) :
    Valid m (l.glue r) := by
  cases l <;> cases r <;> first | exact hl | exact hr | exact .cat hl hr

def get (t : Tree A D) (i : Nat) : Option A :=
  match t with
  | .empty => none
  | .leaf a _ _ => if i = 0 then some a else none
  | .node _ l r =>
    if i < l.info.count then l.get i else r.get (i - l.info.count)

theorem Valid.get_eq {t : Tree A D} (h : Valid m t) (i : Nat) :
    t.get i = t.items[i]? := by
  induction h generalizing i with
  | empty => simp [get, items]
  | single => cases i <;> rfl
  | cat hl hr il ir =>
    rw [items_cat]
    simp only [Tree.cat, get, hl.correct.count]
    split
    · rename_i hi
      rw [List.getElem?_append_left hi, il]
    · rename_i hi
      rw [List.getElem?_append_right (Nat.le_of_not_lt hi), ir]

variable (m)
def replace (t : Tree A D) (i : Nat) (a : Option A) : Tree A D :=
  match t with
  | .empty => .empty
  | .leaf .. =>
    if i = 0 then
      match a with
      | none => .empty
      | some b => single m b
    else t
  | .node _ l r =>
    if i < l.info.count then glue (l.replace i a) r
    else glue l (r.replace (i - l.info.count) a)

def change (xs : List A) (i : Nat) : Option A → List A
  | none => xs.eraseIdx i
  | some x => xs.set i x

variable {m}
theorem Valid.replace {t : Tree A D} (h : Valid m t) (i : Nat) (a : Option A) :
    Valid m (t.replace m i a) := by
  induction h generalizing i with
  | empty => exact .empty
  | single x =>
    cases i with
    | zero => cases a <;> first | exact .empty | exact .single _
    | succ => exact .single _
  | cat hl hr il ir =>
    rw [Tree.cat, Tree.replace]
    split
    · exact (il _).glue hr
    · exact hl.glue (ir _)

theorem Valid.items_replace {t : Tree A D} (h : Valid m t) (i : Nat) (a : Option A) :
    (t.replace m i a).items = change t.items i a := by
  induction h generalizing i with
  | empty => cases a <;> simp [Tree.replace, items, change]
  | single x => cases i <;> cases a <;> rfl
  | cat hl hr il ir =>
    rw [items_cat, Tree.cat, Tree.replace, hl.correct.count]
    split
    · rename_i hi
      rw [items_glue, il]
      cases a <;> simp only [change, List.eraseIdx_append_of_lt_length hi,
        List.set_append_left _ _ hi]
    · rename_i hi
      rw [items_glue, ir]
      have le := Nat.le_of_not_lt hi
      cases a <;> simp only [change, List.eraseIdx_append_of_length_le le,
        List.set_append_right _ _ le]

/-- Root visits for either indexed operation, including unsuccessful searches. -/
def path (t : Tree A D) (i : Nat) : Nat :=
  match t with
  | .empty | .leaf .. => 1
  | .node _ l r =>
    (if i < l.info.count then l.path i else r.path (i - l.info.count)) + 1

theorem path_le (t : Tree A D) (i : Nat) : t.path i ≤ t.height := by
  induction t generalizing i with
  | empty | leaf => exact Nat.le_refl 1
  | node _ l r il ir =>
    simp only [height, path]
    split
    · exact Nat.succ_le_succ ((il i).trans (le_max_left _ _))
    · exact Nat.succ_le_succ ((ir _).trans (le_max_right _ _))

def nodes : Tree A D → Nat
  | .empty | .leaf .. => 1
  | .node _ l r => l.nodes + r.nodes + 1

end Tree

abbrev Index (m : Layout A D) := { t : Tree A D // Tree.Valid m t }

namespace Index
def rows (t : Index m) := t.val.items
def nil : Index m := ⟨.empty, .empty⟩
def one (a : A) : Index m := ⟨.single m a, .single _⟩
def append (l r : Index m) : Index m := ⟨_, l.property.glue r.property⟩
def atIndex (t : Index m) (i : Nat) := t.val.get i
def erase (t : Index m) (i : Nat) : Index m := ⟨_, t.property.replace i none⟩
def update (t : Index m) (i : Nat) (a : A) : Index m := ⟨_, t.property.replace i (some a)⟩

@[simp] theorem rows_nil : (nil (m := m)).rows = [] := rfl
@[simp] theorem rows_one (a : A) : (one (m := m) a).rows = [a] := rfl
@[simp] theorem rows_append (l r : Index m) : (l.append r).rows = l.rows ++ r.rows :=
  Tree.items_glue _ _
@[simp] theorem atIndex_eq (t : Index m) (i : Nat) : t.atIndex i = t.rows[i]? :=
  t.property.get_eq i
@[simp] theorem rows_erase (t : Index m) (i : Nat) : (t.erase i).rows = t.rows.eraseIdx i :=
  t.property.items_replace i none
@[simp] theorem rows_update (t : Index m) (i : Nat) (a : A) :
    (t.update i a).rows = t.rows.set i a := t.property.items_replace i (some a)

/-- Build by joining neighboring pairs, carrying the odd final tree through. -/
def pairs : List (Index m) → List (Index m)
  | a :: b :: rest => a.append b :: pairs rest
  | xs => xs

theorem rows_pairs (xs : List (Index m)) : (pairs xs).flatMap rows = xs.flatMap rows := by
  induction xs using pairs.induct with
  | case1 x y xs ih => simp [pairs, ih]
  | case2 xs h => rw [pairs]; exact h

def merge : Nat → List (Index m) → Index m
  | 0, xs => xs.foldr append nil
  | _ + 1, [] => nil
  | _ + 1, [x] => x
  | n + 1, a :: b :: xs => merge n (pairs (a :: b :: xs))

theorem rows_merge (n : Nat) (xs : List (Index m)) :
    (merge n xs).rows = xs.flatMap rows := by
  induction n generalizing xs with
  | zero =>
    simp only [merge]
    induction xs <;> simp_all
  | succ n ih =>
    match xs with
    | [] => rfl
    | [_] => simp [merge]
    | _ :: _ :: _ => rw [merge, ih, rows_pairs]

def build (xs : List A) : Index m := merge xs.length (xs.map one)

@[simp] theorem rows_build (xs : List A) : (build (m := m) xs).rows = xs := by
  rw [build, rows_merge]
  induction xs <;> simp_all

/-- Materialize in one traversal even for a left-heavy tree. -/
def collect (t : Tree A D) (tail : List A) : List A :=
  match t with
  | .empty => tail
  | .leaf a _ _ => a :: tail
  | .node _ l r => collect l (collect r tail)

theorem collect_eq (t : Tree A D) (xs : List A) : collect t xs = t.items ++ xs := by
  induction t generalizing xs <;> simp_all [collect, Tree.items]

def repack (t : Index m) : Index m := build (collect t.val [])

@[simp] theorem rows_repack (t : Index m) : t.repack.rows = t.rows := by
  rw [repack, rows_build, collect_eq, List.append_nil]
  rfl

theorem same_info {l r : Index m} (h : l.rows = r.rows) : l.val.info = r.val.info :=
  l.property.ordered.2.trans ((congrArg
    (Sequences.OrderedSummary.summary (fun a => (Tree.single m a).info)) h).trans
      r.property.ordered.2.symm)

theorem same_answer {l r : Index m} (h : l.rows = r.rows) (n k : Nat) :
    (l.val.seek n k).answer = (r.val.seek n k).answer := by
  rw [l.property.seek_eq, r.property.seek_eq]
  exact congrArg (fun xs => first k (flat m n xs)) h

end Index
end Incremental.Cursor
