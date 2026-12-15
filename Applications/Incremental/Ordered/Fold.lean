import Applications.Incremental.WeightBuild

/-! Store the ordered summary at every segment. Borrow the balanced
split from the cursor builder, then discard the cursor metadata. -/
namespace Incremental.Ordered
open Sequences.OrderedSummary Cursor.Weight
variable {A M : Type} [Monoid M] (measure : A → M)

inductive Segment (A M : Type) where
  | empty
  | leaf (letter : A) (effect : M)
  | node (size : Nat) (effect : M) (left right : Segment A M)

namespace Segment

def size : Segment A M → Nat
  | .empty => 0
  | .leaf .. => 1
  | .node n .. => n

def effect : Segment A M → M
  | .empty => 1
  | .leaf _ x | .node _ x .. => x

def height : Segment A M → Nat
  | .empty | .leaf .. => 1
  | .node _ _ l r => max l.height r.height + 1

def join (l r : Segment A M) : Segment A M :=
  .node (l.size + r.size) (l.effect * r.effect) l r

inductive Represents : Segment A M → List A → Prop where
  | empty : Represents .empty []
  | leaf (a : A) : Represents (.leaf a (measure a)) [a]
  | join {l r xs ys} : Represents l xs → Represents r ys → Represents (l.join r) (xs ++ ys)

variable {measure} {t : Segment A M} {xs : List A}

theorem Represents.size_eq (h : Represents measure t xs) : t.size = xs.length := by
  induction h with
  | empty | leaf => rfl
  | join _ _ l r => rw [List.length_append]; exact congrArg₂ (· + ·) l r

theorem Represents.effect_eq (h : Represents measure t xs) :
    t.effect = summary measure xs := by
  induction h with
  | empty | leaf => simp [effect]
  | join _ _ l r => rw [summary_append]; exact congrArg₂ (· * ·) l r

variable (measure)

def annotate : Cursor.Tree A Unit → Segment A M
  | .empty => .empty
  | .leaf a .. => .leaf a (measure a)
  | .node _ l r => (annotate l).join (annotate r)

theorem annotate_spec (t : Cursor.Tree A Unit) :
    Represents measure (annotate measure t) t.items ∧
      (annotate measure t).height = t.height := by
  induction t with
  | empty => exact ⟨.empty,rfl⟩
  | leaf a => exact ⟨.leaf a,rfl⟩
  | node _ _ _ l r =>
    exact ⟨.join l.1 r.1, congrArg (· + 1) (congrArg₂ max l.2 r.2)⟩

def layout (A : Type) : Cursor.Layout A Unit := ⟨fun _ => 1,fun _ => []⟩

def prepare (xs : List A) := annotate measure (build (layout A) xs)

theorem prepare_spec (xs : List A) :
    Represents measure (prepare measure xs) xs ∧
    (prepare measure xs).height ≤ 3 * Nat.clog 2 xs.length + 1 := by
  obtain ⟨h,e,_⟩ := build_spec (layout A) xs
  obtain ⟨v,c⟩ := annotate_spec measure (build (layout A) xs)
  have b := h.height_le
  rw [h.valid.correct.count,e] at b
  rw [e] at v
  exact ⟨v,c.le.trans (b.trans (Nat.add_le_add_right (rank_le _) _))⟩

end Segment

end Incremental.Ordered
