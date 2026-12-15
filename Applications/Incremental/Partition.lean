import Applications.Incremental.CursorEdits

/-! Partition a measured sequence at the item covering a relative offset.
Equality at a join goes right. Zero-width items cannot cover a position. -/
namespace Incremental.Cursor.Tree
variable {A D : Type} {m : Layout A D}

structure Split (A D : Type) where
  left : Tree A D
  item : A
  offset : Nat
  right : Tree A D
  visits : Nat
  copies : Nat

/-- Count an internal node only when glue constructs one. -/
def glueCost : Tree A D → Tree A D → Nat
  | .empty, _ | _, .empty => 0
  | _, _ => 1

def partition (t : Tree A D) (k : Nat) : Option (Split A D) :=
  match t with
  | .empty => none
  | .leaf a w _ => if k < w then some ⟨.empty, a, k, .empty, 1, 0⟩ else none
  | .node _ l r =>
    if k < l.info.width then
      (l.partition k).map fun p =>
        { p with
          right := p.right.glue r, visits := p.visits + 1,
          copies := p.copies + glueCost p.right r }
    else
      (r.partition (k - l.info.width)).map fun p =>
        { p with
          left := l.glue p.left, visits := p.visits + 1,
          copies := p.copies + glueCost l p.left }

structure Covers (m : Layout A D) (t : Tree A D) (k : Nat) (p : Split A D) : Prop where
  left : Valid m p.left
  right : Valid m p.right
  rows : t.items = p.left.items ++ p.item :: p.right.items
  position : k = extent m p.left.items + p.offset
  inside : p.offset < m.width p.item
  cost : p.visits ≤ t.height

theorem Valid.partition {t : Tree A D} (h : Valid m t) (k : Nat) (hk : k < t.info.width) :
    ∃ p, t.partition k = some p ∧ Covers m t k p := by
  induction h generalizing k with
  | empty => contradiction
  | single a =>
    change k < m.width a at hk
    refine ⟨⟨.empty, a, k, .empty, 1, 0⟩, by simp [Tree.partition, Tree.single, hk],
      .empty, .empty, rfl, ?_, hk, Nat.le_refl _⟩
    exact (Nat.zero_add k).symm
  | @cat l r hl hr il ir =>
    change k < l.info.width + r.info.width at hk
    simp only [Tree.cat, Tree.partition]
    split
    · rename_i lt
      obtain ⟨p, hp, spec⟩ := il k lt
      rw [hp, Option.map_some]
      refine ⟨_, rfl, spec.left, spec.right.glue hr, ?_, spec.position, spec.inside,
        Nat.succ_le_succ (spec.cost.trans (le_max_left ..))⟩
      simp [items, spec.rows]
    · rename_i ge
      obtain ⟨p, hp, spec⟩ := ir (k - l.info.width) (by omega)
      rw [hp, Option.map_some]
      refine ⟨_, rfl, hl.glue spec.left, spec.right, ?_, ?_, spec.inside,
        Nat.succ_le_succ (spec.cost.trans (le_max_right ..))⟩
      · simp [items, spec.rows]
      · simp only [items_glue, extent_append, ← hl.correct.width]
        have := spec.position
        omega

/-- Read the same leaf without constructing either side of the split. -/
def covering (t : Tree A D) (k : Nat) : Option (A × Nat × Nat) :=
  match t with
  | .empty => none
  | .leaf a w _ => if k < w then some (a, k, 1) else none
  | .node _ l r =>
    let hit := if k < l.info.width then l.covering k else r.covering (k - l.info.width)
    hit.map fun (x,i,n) => (x,i,n+1)

theorem covering_eq (t : Tree A D) (k : Nat) :
    t.covering k = (t.partition k).map fun p => (p.item, p.offset, p.visits) := by
  induction t generalizing k with
  | empty => rfl
  | leaf => simp only [covering, partition]; split <;> rfl
  | node _ l r il ir =>
    simp only [covering, partition, il, ir]
    split <;> rw [Option.map_map, Option.map_map] <;> rfl

end Incremental.Cursor.Tree

namespace Incremental.Cursor.Index
variable {A D : Type} {m : Layout A D}

def divide (t : Index m) (k : Nat) (h : k < t.val.info.width) :
    { p : Tree.Split A D // Tree.Covers m t.val k p ∧ t.val.partition k = some p } :=
  let p := t.val.partition k
  have someP : p.isSome := Option.isSome_iff_exists.mpr
    (let ⟨x,hx,_⟩ := t.property.partition k h; ⟨x,hx⟩)
  ⟨p.get someP, by
    obtain ⟨x,hx,spec⟩ := t.property.partition k h
    have eq : p.get someP = x := Option.some.inj ((Option.some_get someP).trans hx)
    rw [eq]
    exact ⟨spec,hx⟩⟩

end Incremental.Cursor.Index
