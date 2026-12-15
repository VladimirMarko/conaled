import Applications.Incremental.WeightJoin

/-! Partition at the covering leaf, restoring balance on both sides. -/
namespace Incremental.Cursor.Weight
open Tree
variable {A D : Type} {m : Layout A D} {t : Tree A D} {k : Nat}

structure Parts (A D : Type) extends Split A D where
  calls : Nat

def partition (t : Tree A D) (k : Nat) : Option (Parts A D) :=
  match t with
  | .empty => none
  | .leaf a w _ => if k < w then some ⟨⟨.empty,a,k,.empty,1,0⟩,0⟩ else none
  | .node _ l r =>
    if k < l.info.width then
      (partition l k).map fun p =>
        let z := join p.right r
        {p with
          right := z.tree, calls := p.calls + z.calls,
          visits := p.visits + 1, copies := p.copies + z.copies}
    else
      (partition r (k-l.info.width)).map fun p =>
        let z := join l p.left
        {p with
          left := z.tree, calls := p.calls + z.calls,
          visits := p.visits + 1, copies := p.copies + z.copies}

structure Divides (m : Layout A D) (t : Tree A D) (k : Nat) (p : Parts A D) : Prop where
  covers : Covers m t k p.toSplit
  left : Balanced m p.left
  right : Balanced m p.right
  copies : p.copies ≤ 3*p.calls
  calls : p.calls + 1 ≤ p.visits + rank p.left.info.count + rank p.right.info.count

variable {p : Parts A D}

theorem Divides.count (h : Divides m t k p) (ht : Balanced m t) :
    t.info.count = p.left.info.count + (p.right.info.count + 1) := by
  rw [ht.valid.correct.count, h.covers.rows, List.length_append, List.length_cons,
    h.left.valid.correct.count, h.right.valid.correct.count]

theorem Divides.cost (h : Divides m t k p) (ht : Balanced m t) :
    p.visits ≤ rank t.info.count + 1 ∧ p.calls ≤ 3*rank t.info.count ∧
      p.copies ≤ 9*rank t.info.count := by
  have cnt := h.count ht
  have hl := rank_mono (show p.left.info.count ≤ t.info.count by omega)
  have hr := rank_mono (show p.right.info.count ≤ t.info.count by omega)
  have visits := h.covers.cost.trans ht.height_le
  have calls := h.calls
  have copies := h.copies
  omega

theorem partition_spec (ht : Balanced m t) (hk : k < t.info.width) :
    ∃ p, partition t k = some p ∧ Divides m t k p := by
  induction ht generalizing k with
  | empty => contradiction
  | single a =>
    change k < m.width a at hk
    refine ⟨⟨⟨.empty,a,k,.empty,1,0⟩,0⟩, by simp [partition, Tree.single, hk],
      ⟨.empty,.empty,rfl,(Nat.zero_add k).symm,hk,le_rfl⟩,.empty,.empty,le_rfl,?_⟩
    exact Nat.le_add_right_of_le (Nat.le_add_right _ _)
  | @cat l r hl hr c il ir =>
    change k < l.info.width + r.info.width at hk
    simp only [Tree.cat, partition]
    unfold Close at c
    split
    · rename_i lt
      obtain ⟨p,hp,h⟩ := il lt
      rw [hp, Option.map_some]
      have z := join_spec h.right hr
      have cnt := h.count hl
      have steps := z.left (by omega)
      have ih := h.calls
      have cp := h.copies
      have cz := z.copies
      refine ⟨_,rfl,⟨h.left.valid,z.balanced.valid,?_,h.covers.position,h.covers.inside,
        Nat.succ_le_succ (h.covers.cost.trans (le_max_left ..))⟩,h.left,z.balanced,?_,?_⟩
      · simp [items, h.covers.rows, z.rows]
      · dsimp only; omega
      · dsimp only; rw [z.count h.right hr]; omega
    · rename_i ge
      obtain ⟨p,hp,h⟩ := ir (k := k-l.info.width) (by omega)
      rw [hp, Option.map_some]
      have z := join_spec hl h.left
      have cnt := h.count hr
      have steps := z.right (by omega)
      have ih := h.calls
      have cp := h.copies
      have cz := z.copies
      refine ⟨_,rfl,⟨z.balanced.valid,h.right.valid,?_,?_,h.covers.inside,
        Nat.succ_le_succ (h.covers.cost.trans (le_max_right ..))⟩,z.balanced,h.right,?_,?_⟩
      · simp [items, h.covers.rows, z.rows]
      · dsimp only
        rw [z.rows, extent_append, ← hl.valid.correct.width]
        have := h.covers.position
        omega
      · dsimp only; omega
      · dsimp only; rw [z.count hl h.left]; omega

def divide (ht : Balanced m t) (k : Nat) (hk : k < t.info.width) :
    { p : Parts A D // Divides m t k p ∧ partition t k = some p } :=
  let out := partition t k
  have someP : out.isSome := Option.isSome_iff_exists.mpr
    (let ⟨p,hp,_⟩ := partition_spec ht hk; ⟨p,hp⟩)
  ⟨out.get someP, by
    obtain ⟨p,hp,spec⟩ := partition_spec ht hk
    have eq : out.get someP = p := Option.some.inj ((Option.some_get someP).trans hp)
    rw [eq]
    exact ⟨spec,hp⟩⟩

theorem divide_view (ht : Balanced m t) (k : Nat) (hk : k < t.info.width) :
    (divide ht k hk).val.toSplit.view = (Index.divide ⟨t,ht.valid⟩ k hk).val.view :=
  (divide ht k hk).property.1.covers.view_eq (Index.divide ⟨t,ht.valid⟩ k hk).property.1 rfl

end Incremental.Cursor.Weight
