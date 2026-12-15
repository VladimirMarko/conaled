import Applications.Search.PositiveTrie.Finite

/-! A stored entry takes priority over a first-match batch. The old
table may have a nonempty default. An explicit empty slot is still
vacant even in such a table. -/
namespace Search.PositiveTrie

universe u
variable {α : Type u}

namespace SparseMap

def overlay (d : Option α) : SparseMap α → SparseMap α → SparseMap α
  | t, .nil => t
  | .nil, .node a l r => if d.isSome then .nil else .node a l r
  | .node a l r, .node b x y =>
    .node (a <|> b) (overlay d l x) (overlay d r y)

theorem graft (b : SparseMap α) : overlay none .nil b = b := by cases b <;> rfl

theorem look_overlay (d : Option α) (k : PosNum) (t b : SparseMap α) :
    look d k (overlay d t b) = (look d k t <|> find k b) := by
  induction k generalizing t b with
  | one => cases t <;> cases b <;> cases d <;> simp [overlay,find,look_one_node,look_leaf]
  | bit0 k ih => cases t <;> cases b <;> cases d <;>
      simp [overlay,find,look_bit0_node,look_leaf,ih]
  | bit1 k ih => cases t <;> cases b <;> cases d <;>
      simp [overlay,find,look_bit1_node,look_leaf,ih]

def fill (d : Option α) (k : PosNum) (v : α) (t : SparseMap α) :=
  if (look d k t).isSome then t else ins d k (some v) t

private theorem fill_left (d : Option α) (k : PosNum) (v : α) (a : Option α) (l r : SparseMap α) :
    fill d (.bit0 k) v (.node a l r) = .node a (fill d k v l) r := by
  cases h : look d k l <;> simp [fill,look_bit0_node,ins,h]

private theorem fill_right (d : Option α) (k : PosNum) (v : α) (a : Option α) (l r : SparseMap α) :
    fill d (.bit1 k) v (.node a l r) = .node a l (fill d k v r) := by
  cases h : look d k r <;> simp [fill,look_bit1_node,ins,h]

theorem overlay_add (d : Option α) (k : PosNum) (v : α) (t b : SparseMap α) :
    overlay d t (add k v b) = overlay d (fill d k v t) b := by
  induction k generalizing t b with
  | one =>
    cases t with
    | nil => cases d <;> cases b <;> simp [overlay,graft,fill,ins,add,look_leaf]
    | node a l r => cases a <;> cases b <;> simp [overlay,fill,ins,add,look_one_node]
  | bit0 k ih =>
    cases t with
    | nil =>
      cases d with
      | some => cases b <;> rfl
      | none =>
        cases b with
        | nil => rfl
        | node a x y =>
          have p := ih .nil x
          simpa [add,overlay,graft,fill,look_leaf,ins] using congrArg (fun z => BinaryTree.node a z y) p
    | node a l r =>
      rw [fill_left]
      cases b <;> simp [overlay,add,ins,show ∀ b, overlay d l (ins none k (some v) b) =
        overlay d (fill d k v l) b from ih l]
  | bit1 k ih =>
    cases t with
    | nil =>
      cases d with
      | some => cases b <;> rfl
      | none =>
        cases b with
        | nil => rfl
        | node a x y =>
          have p := ih .nil y
          simpa [add,overlay,graft,fill,look_leaf,ins] using congrArg (BinaryTree.node a x) p
    | node a l r =>
      rw [fill_right]
      cases b <;> simp [overlay,add,ins,show ∀ b, overlay d r (ins none k (some v) b) =
        overlay d (fill d k v r) b from ih r]

end SparseMap
end Search.PositiveTrie
