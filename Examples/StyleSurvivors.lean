import Examples.StyleGroup
import Examples.StyleNames

/-! Count untouched rows and bytes while the editor still has its
context. The two boundary records are part of the recognition window. -/
namespace StyleRepair.TextEdit.Names
open Incremental.Cursor Weight Window Local

structure Size where
  rows : Nat
  bytes : Nat
  deriving Repr, DecidableEq

def size (xs : List Line) : Size := ⟨xs.length, format.size xs⟩

def includeTree (s : Size) (t : Tree Line Unit) : Size :=
  ⟨s.rows + t.info.count,s.bytes + t.info.width⟩

def survivors : Path Line Unit → Size × Size
  | .hole => (⟨0,0⟩,⟨0,0⟩)
  | .left l p => let (a,b) := survivors p; (includeTree a l,b)
  | .right p r => let (a,b) := survivors p; (a,includeTree b r)
  | .compose p q => ((survivors p).1,(survivors q).2)

theorem size_eq (xs : List Line) : format.size xs = extent measure xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Incremental.Postings.Format.size,ih]; rfl

theorem survivors_eq {p : Path Line Unit} {xs ys : List Line} (h : Fits measure p xs ys) :
    survivors p = (size xs,size ys) := by
  induction h with
  | hole => rfl
  | left ht _ ih =>
    simp only [survivors,ih,includeTree,size,size_eq,List.length_append,extent_append,
      ht.valid.correct.count,ht.valid.correct.width,Nat.add_comm]
  | right _ ht ih =>
    simp only [survivors,ih,includeTree,size,size_eq,List.length_append,extent_append,
      ht.valid.correct.count,ht.valid.correct.width]
  | compose _ _ il ir => rw [survivors,il,ir]

variable {f : File}

private theorem before (h : Balanced measure f.body.val) (k : Nat) :
    ∃ rest, f.body.rows = (edge f h k).cut.left.rows ++ rest ∧
      extent measure (edge f h k).cut.left.rows ≤ k - 2 := by
  unfold edge
  dsimp only
  split
  · exact ⟨_,rfl,Nat.zero_le _⟩
  split
  · rename_i ok
    have c := (divide h _ ok).property.1.covers
    exact ⟨_,c.rows,c.position.ge.trans' (Nat.le_add_right ..)⟩
  · rename_i out
    refine ⟨[],(List.append_nil _).symm,?_⟩
    exact h.valid.correct.width.ge.trans (Nat.le_of_not_lt out)

private theorem after (h : Balanced measure f.body.val) (k : Nat) (le : k ≤ f.size) :
    ∃ front, f.body.rows = front ++ (edge f h k).cut.right.rows ∧
      k - 2 ≤ extent measure front := by
  unfold edge
  dsimp only
  split
  · exact ⟨[],rfl,by omega⟩
  split
  · rename_i ok
    let p := (divide h _ ok).val
    have c := (divide h _ ok).property.1.covers
    refine ⟨p.left.items ++ [p.item],?_,?_⟩
    · rw [List.append_assoc]; exact c.rows
    · rw [extent_append,extent,extent,Nat.add_zero,c.position]
      exact Nat.add_le_add_left c.inside.le _
  · refine ⟨f.body.rows,(List.append_nil _).symm,?_⟩
    unfold File.size at le
    rw [h.valid.correct.width] at le
    unfold Index.rows
    omega

theorem window (h : Balanced measure f.body.val) {i j : Nat} (le : i ≤ j) (ok : j ≤ f.size) :
    ∃ mid, f.body.rows = (edge f h i).cut.left.rows ++ (mid ++ (edge f h j).cut.right.rows) := by
  obtain ⟨rest,l,lo⟩ := before h i
  obtain ⟨front,r,hi⟩ := after h j ok
  rcases List.append_eq_append_iff.mp (l.symm.trans r) with ⟨mid,_,e⟩ | ⟨mid,e,_⟩
  · exact ⟨mid,l.trans (by rw [e])⟩
  · rw [e,extent_append] at lo
    cases mid with
    | nil => exact ⟨[],by rw [e,List.append_nil,List.nil_append,r]⟩
    | cons a as =>
      rw [extent] at lo
      have pos : 0 < measure.width a := Nat.zero_lt_succ _
      omega

end StyleRepair.TextEdit.Names
