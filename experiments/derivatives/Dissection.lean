import Applications.Parallel.Shape
import Mathlib.Logic.Equiv.Defs

/-! Dissections of fixed product shapes, with processed leaves on the left. -/
namespace Dissection
open Applications.Parallel

variable {A B C : Type}

/-- The diagonal case A = B stores ordinary one-hole contexts. -/
@[reducible] def Cut : Shape → Type → Type → Type
  | .empty, _, _ => Empty
  | .leaf, _, _ => Unit
  | .prod s t, A, B => (Cut s A B × t.Data B) ⊕ (s.Data A × Cut t A B)

def plug (f : A → C) (g : B → C) (x : C) : (s : Shape) → Cut s A B → s.Data C
  | .empty, c => nomatch c
  | .leaf, _ => x
  | .prod s t, .inl (c, y) => (plug f g x s c, t.map g y)
  | .prod s t, .inr (y, c) => (s.map f y, plug f g x t c)

def assemble (t : Shape) (i : Cut t A B) :
    (s : Shape) → Cut s (t.Data A) (t.Data B) → Cut (s.subst t) A B
  | .empty, c => nomatch c
  | .leaf, _ => i
  | .prod s r, .inl (c, y) => .inl (assemble t i s c, r.join t y)
  | .prod s r, .inr (y, c) => .inr (s.join t y, assemble t i r c)

def separate (t : Shape) : (s : Shape) → Cut (s.subst t) A B →
    Cut s (t.Data A) (t.Data B) × Cut t A B
  | .empty, c => nomatch c
  | .leaf, c => ((), c)
  | .prod s r, .inl (c, y) =>
    let p := separate t s c
    (.inl (p.1, r.split t y), p.2)
  | .prod s r, .inr (y, c) =>
    let p := separate t r c
    (.inr (s.split t y, p.1), p.2)

def chain (s t : Shape) :
    Cut s (t.Data A) (t.Data B) × Cut t A B ≃ Cut (s.subst t) A B where
  toFun p := assemble t p.2 s p.1
  invFun := separate t s
  left_inv := by
    rintro ⟨c, i⟩
    induction s with
    | empty => cases c
    | leaf => cases c; rfl
    | prod s r hs hr => rcases c with ⟨c,y⟩ | ⟨y,c⟩ <;> simp [assemble, separate, hs, hr]
  right_inv := by
    intro c
    induction s with
    | empty => cases c
    | leaf => rfl
    | prod s r hs hr => rcases c with ⟨c,y⟩ | ⟨y,c⟩ <;> simp [assemble, separate, hs, hr] <;> rfl

theorem map_join (f : A → C) (s t : Shape) (y : s.Data (t.Data A)) :
    (s.subst t).map f (s.join t y) = s.join t (s.map (t.map f) y) := by
  induction s with
  | empty => rfl
  | leaf => rfl
  | prod s r hs hr => simp [Shape.subst, Shape.map, Shape.join, hs, hr]

theorem plug_chain (f : A → C) (g : B → C) (x : C) (s t : Shape)
    (c : Cut s (t.Data A) (t.Data B)) (i : Cut t A B) :
    plug f g x (s.subst t) ((chain (A := A) (B := B) s t).toFun (c, i)) =
      s.join t (plug (t.map f) (t.map g) (plug f g x t i) s c) := by
  change plug f g x _ (assemble t i s c) = _
  induction s with
  | empty => cases c
  | leaf => rfl
  | prod s r hs hr =>
    rcases c with ⟨c,y⟩ | ⟨y,c⟩ <;>
      simp [assemble, Shape.subst, plug, Shape.join, map_join, hs, hr]

example (s : Shape) (c : Cut (s.subst .empty) A B) : False :=
  Empty.elim ((chain (A := A) (B := B) s .empty).invFun c).2

example (x : Nat) :
    plug id id x Shape.pairShape (.inl ((), x)) =
    plug id id x Shape.pairShape (.inr (x, ())) := rfl

example (x : Nat) : (.inl ((), x) : Cut Shape.pairShape Nat Nat) ≠ .inr (x, ()) :=
  Sum.inl_ne_inr

def sides : (s : Shape) → Cut s A B → List A × List B
  | .empty, c => nomatch c
  | .leaf, _ => ([], [])
  | .prod s t, .inl (c, y) =>
    let p := sides s c
    (p.1, p.2 ++ t.flatten y)
  | .prod s t, .inr (y, c) =>
    let p := sides t c
    (s.flatten y ++ p.1, p.2)

theorem ordered (f : A → C) (g : B → C) (x : C) (s : Shape) (c : Cut s A B) :
    s.flatten (plug f g x s c) =
      (sides s c).1.map f ++ x :: (sides s c).2.map g := by
  induction s with
  | empty => cases c
  | leaf => rfl
  | prod s t hs ht =>
    rcases c with ⟨c,y⟩ | ⟨y,c⟩ <;> simp [plug, sides, Shape.flatten, hs, ht]

/-- Consume the focus and move it into the processed prefix of the list view. -/
theorem advance (f : A → C) (g : B → C) (step : B → A)
    (ok : ∀ b, f (step b) = g b) (x : B) (s : Shape) (c : Cut s A B) :
    ((sides s c).1 ++ [step x]).map f ++ (sides s c).2.map g =
      s.flatten (plug f g (g x) s c) := by
  simp [ordered, ok]

example (n m : Nat) (b : Bool) :
    [(n, b), (m, true)].map Prod.fst =
      Shape.pairShape.flatten
        (plug Prod.fst id m Shape.pairShape (.inr ((n,b), ()))) :=
  advance Prod.fst id (fun k => (k, true)) (fun _ => rfl) m Shape.pairShape (.inr ((n,b), ()))

#print axioms chain
#print axioms plug_chain
#print axioms advance

/-- An input can start the traversal or resume it with a processed item. -/
abbrev State (s : Shape) (A B X Y : Type) := s.Data X ⊕ (Y × Cut s A B)

abbrev In (s : Shape) (A B : Type) := State s A B B A
abbrev Out (s : Shape) (A B : Type) := State s A B A B

variable {s t : Shape}

private def rightOut (a : s.Data A) : Out t A B → Out (.prod s t) A B
  | .inl y => .inl (a,y)
  | .inr (b,c) => .inr (b,.inr (a,c))

private def leftIn (b : t.Data B) : In s A B → In (.prod s t) A B
  | .inl x => .inl (x,b)
  | .inr (a,c) => .inr (a,.inl (c,b))

private def forward (l : In s A B ≃ Out s A B) (r : In t A B ≃ Out t A B)
    (b : t.Data B) (x : In s A B) : Out (.prod s t) A B :=
  match l.toFun x with
  | .inl a => rightOut a (r.toFun (.inl b))
  | .inr (y,c) => .inr (y,.inl (c,b))

private def backward (l : In s A B ≃ Out s A B) (r : In t A B ≃ Out t A B)
    (a : s.Data A) (y : Out t A B) : In (.prod s t) A B :=
  match r.invFun y with
  | .inl b => leftIn b (l.invFun (.inl a))
  | .inr (x,c) => .inr (x,.inr (a,c))

private def next (l : In s A B ≃ Out s A B) (r : In t A B ≃ Out t A B) :
    In (.prod s t) A B → Out (.prod s t) A B
  | .inl (x,b) => forward l r b (.inl x)
  | .inr (a,.inl (c,b)) => forward l r b (.inr (a,c))
  | .inr (a,.inr (x,c)) => rightOut x (r.toFun (.inr (a,c)))

private def prev (l : In s A B ≃ Out s A B) (r : In t A B ≃ Out t A B) :
    Out (.prod s t) A B → In (.prod s t) A B
  | .inl (a,y) => backward l r a (.inl y)
  | .inr (b,.inl (c,y)) => leftIn y (l.invFun (.inr (b,c)))
  | .inr (b,.inr (a,c)) => backward l r a (.inr (b,c))

private theorem prev_rightOut (l : In s A B ≃ Out s A B) (r : In t A B ≃ Out t A B)
    (a : s.Data A) (y : Out t A B) :
    prev l r (rightOut a y) = backward l r a y := by
  rcases y with y | ⟨b,c⟩ <;> rfl

private theorem next_leftIn (l : In s A B ≃ Out s A B) (r : In t A B ≃ Out t A B)
    (b : t.Data B) (x : In s A B) :
    next l r (leftIn b x) = forward l r b x := by
  rcases x with x | ⟨a,c⟩ <;> rfl

private theorem prev_forward (l : In s A B ≃ Out s A B) (r : In t A B ≃ Out t A B)
    (b : t.Data B) (x : In s A B) :
    prev l r (forward l r b x) = leftIn b x := by
  unfold forward
  split <;> rename_i h
  · rw [prev_rightOut, backward, r.left_inv, ← h, l.left_inv]
  · rw [prev, ← h, l.left_inv]

private theorem next_backward (l : In s A B ≃ Out s A B) (r : In t A B ≃ Out t A B)
    (a : s.Data A) (y : Out t A B) :
    next l r (backward l r a y) = rightOut a y := by
  unfold backward
  split <;> rename_i h
  · rw [next_leftIn, forward, l.right_inv, ← h, r.right_inv]
  · rw [next, ← h, r.right_inv]

def step : (s : Shape) → In s A B ≃ Out s A B
  | .empty => {
      toFun := fun | .inl _ => .inl PUnit.unit | .inr (_,c) => nomatch c
      invFun := fun | .inl _ => .inl PUnit.unit | .inr (_,c) => nomatch c
      left_inv := by rintro (_|⟨_,c⟩); rfl; cases c
      right_inv := by rintro (_|⟨_,c⟩); rfl; cases c }
  | .leaf => {
      toFun := fun | .inl b => .inr (b,()) | .inr (a,_) => .inl a
      invFun := fun | .inl a => .inr (a,()) | .inr (b,_) => .inl b
      left_inv := by rintro (_|⟨_,_⟩) <;> rfl
      right_inv := by rintro (_|⟨_,_⟩) <;> rfl }
  | .prod s t => {
      toFun := next (step s) (step t)
      invFun := prev (step s) (step t)
      left_inv := by
        rintro (⟨x,y⟩|⟨a,⟨c,y⟩|⟨x,c⟩⟩)
        · rw [next, prev_forward]; rfl
        · rw [next, prev_forward]; rfl
        · rw [next, prev_rightOut, backward, Equiv.left_inv]
      right_inv := by
        rintro (⟨x,y⟩|⟨b,⟨c,y⟩|⟨x,c⟩⟩)
        · rw [prev, next_backward]; rfl
        · rw [prev, next_leftIn, forward, Equiv.right_inv]
        · rw [prev, next_backward]; rfl }

def before (f : A → C) (g : B → C) (s : Shape) : In s A B → s.Data C
  | .inl x => s.map g x
  | .inr (a,c) => plug f g (f a) s c

def after (f : A → C) (g : B → C) (s : Shape) : Out s A B → s.Data C
  | .inl x => s.map f x
  | .inr (b,c) => plug f g (g b) s c

private theorem after_rightOut (f : A → C) (g : B → C) (a : s.Data A) (y : Out t A B) :
    after f g (.prod s t) (rightOut a y) = (s.map f a, after f g t y) := by
  rcases y with y | ⟨b,c⟩ <;> rfl

/-- Moving through a boundary preserves the whole interpreted shape. -/
theorem step_correct (f : A → C) (g : B → C) (s : Shape) (x : In s A B) :
    after f g s ((step s).toFun x) = before f g s x := by
  induction s with
  | empty => rcases x with _ | ⟨_,c⟩; rfl; cases c
  | leaf => rcases x with _ | ⟨_,_⟩ <;> rfl
  | prod s t hs ht =>
    have left (b : t.Data B) (z : In s A B) :
        after f g (.prod s t) (forward (step s) (step t) b z) =
          (before f g s z, t.map g b) := by
      rw [← hs, forward]
      split <;> rename_i h <;> rw [h]
      · rw [after_rightOut, ht]; rfl
      · rfl
    rw [step]
    rcases x with ⟨x,y⟩ | ⟨a,⟨c,y⟩|⟨x,c⟩⟩
    · exact left y (.inl x)
    · exact left y (.inr (a,c))
    · exact (after_rightOut f g x ((step t).toFun (.inr (a,c)))).trans
        (congrArg (fun z => (s.map f x,z)) (ht (.inr (a,c))))

example (y : Nat) (a : Bool) :
    (step (A := Bool) (B := Nat) Shape.pairShape).toFun (.inr (a,.inl ((),y))) =
      .inr (y,.inr (a,())) := rfl

open Shape (pairShape)

private def side {X : Type} (x : X) : Bool → Cut pairShape X X
  | false => .inl ((),x)
  | true => .inr (x,())

/-- All four addresses rebuild the same data, retaining both choices in the cut. -/
example (x : Nat) (outer inner : Bool) :
    let e := chain (A := Nat) (B := Nat) pairShape pairShape
    let p := (side (x,x) outer, side x inner)
    e.invFun (e.toFun p) = p ∧
      plug id id x (pairShape.subst pairShape) (e.toFun p) = ((x,x),(x,x)) := by
  refine ⟨Equiv.left_inv _ _, ?_⟩
  refine (plug_chain (A := Nat) (B := Nat) id id x pairShape pairShape
    (side (x,x) outer) (side x inner)).trans ?_
  cases outer <;> cases inner <;> rfl

example (y : Nat) (a : Bool) :
    after Bool.toNat id pairShape
      ((step pairShape).toFun (.inr (a,.inl ((),y)))) = (a.toNat,y) :=
  step_correct Bool.toNat id pairShape (.inr (a,.inl ((),y)))

#print axioms step
#print axioms step_correct
end Dissection
