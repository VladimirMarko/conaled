import Applications.Incremental.PostingEdit
import Applications.Incremental.WeightBuild
import Applications.Incremental.WeightRange

/-! Each hit starts a positive-width span that runs up to the next
hit or the end. Initial silence needs only one scalar. -/
namespace Incremental.Postings.Gaps
open Cursor Weight

def spans : Format Nat Unit := ⟨id,fun _ => some ()⟩

def layout : Layout Nat Unit := ⟨spans.width,fun _ => [()]⟩

abbrev starts (n : Nat) (xs : List Nat) := sites spans () n xs

theorem span_size (xs : List Nat) : spans.size xs = extent layout xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Format.size,ih]; rfl

theorem starts_cons (n a : Nat) (xs : List Nat) :
    starts n (a :: xs) = n :: starts (n + (a+1)) xs := by
  rw [starts,sites]; rfl

structure Block where
  lead : Nat
  tree : Tree Nat Unit
  balanced : Balanced layout tree

def blank (w : Nat) : Block := ⟨w,.empty,.empty⟩

def Block.width (b : Block) := b.lead + b.tree.info.width

def Block.hits (b : Block) (n : Nat) := starts (n+b.lead) b.tree.items

theorem Block.size (b : Block) : b.tree.info.width = spans.size b.tree.items :=
  b.balanced.valid.correct.width.trans (span_size _).symm

def Block.seek (b : Block) (n k : Nat) :=
  if b.tree.info.hits (n+b.lead) k then (b.tree.seek (n+b.lead) k).answer.map Prod.fst
  else none

private theorem first_eq (n k : Nat) (xs : List Nat) :
    (first k (flat layout n xs)).map Prod.fst = (starts n xs).find? (k ≤ ·) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih =>
    rw [starts_cons]
    change (first k ((n,()) :: flat layout (n+(a+1)) xs)).map Prod.fst = _
    by_cases h : k ≤ n <;> simp [first,h] at *
    exact ih _

theorem Block.seek_eq (b : Block) (n k : Nat) :
    b.seek n k = (b.hits n).find? (k ≤ ·) := by
  rw [seek,b.balanced.valid.correct.hits,b.balanced.valid.seek_eq,hits,← first_eq]
  cases first k _ <;> rfl

/-- Capture the side surviving a cut through the span covering the
previous byte. A hit at the cut belongs to the right. -/
structure Boundary (b : Block) (cut : Nat) (p : Parts Nat Unit) : Prop where
  rows : b.tree.items = p.left.items ++ p.item :: p.right.items
  position : cut = b.lead + spans.size p.left.items + (p.offset+1)
  inside : p.offset ≤ p.item

theorem boundary (b : Block) (cut : Nat) (gt : b.lead < cut)
    (ok : cut-b.lead-1 < b.tree.info.width) :
    Boundary b cut (divide b.balanced _ ok).val := by
  have c := (divide b.balanced _ ok).property.1.covers
  refine ⟨c.rows,?_,Nat.le_of_lt_succ c.inside⟩
  rw [span_size]
  have pos := c.position
  omega

variable {b : Block} {cut : Nat} {p : Parts Nat Unit}

theorem Boundary.left (h : Boundary b cut p) (n : Nat) :
    (b.hits n).filter (· < n+cut) =
      starts (n+b.lead) p.left.items ++ [n+b.lead+spans.size p.left.items] := by
  rw [Block.hits,h.rows,starts,sites_append,← starts,← starts,starts_cons,
    List.filter_append,List.filter_cons_of_pos (by have := h.position; simp; omega)]
  have a := h.position
  have d := h.inside
  rw [List.filter_eq_self.mpr (by intro i hi; have := (bounds spans hi).2; simp; omega),
    List.filter_eq_nil_iff.mpr (by intro i hi; have := (bounds spans hi).1; simp; omega)]

theorem Boundary.right (h : Boundary b cut p) (n : Nat) :
    (b.hits n).filter (n+cut ≤ ·) =
      starts (n+cut+(p.item-p.offset)) p.right.items := by
  have a := h.position
  have d := h.inside
  rw [Block.hits,h.rows,starts,sites_append,← starts,← starts,starts_cons,
    List.filter_append,List.filter_cons_of_neg (by simp; omega),
    List.filter_eq_nil_iff.mpr (by intro i hi; have := (bounds spans hi).2; simp; omega),
    List.filter_eq_self.mpr (by intro i hi; have := (bounds spans hi).1; simp; omega),
    List.nil_append]
  congr 1
  omega

end Incremental.Postings.Gaps
