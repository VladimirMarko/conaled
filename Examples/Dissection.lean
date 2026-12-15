import Applications.Parallel.DissectionCounting

/-! Examples distinguishing equality of data, equality of cuts and equality of counts. -/
namespace Examples.Dissection
open Applications.Parallel Applications.Parallel.Dissection

variable {A B : Type}

private theorem empty_inner (s : Shape) (c : Cut (s.subst .empty) A B) : False :=
  Empty.elim ((chain (A := A) (B := B) s .empty).invFun c).2

private theorem plug_equal (x : Nat) :
    plug id id x Shape.pairShape (.inl ((), x)) =
    plug id id x Shape.pairShape (.inr (x, ())) := rfl

private theorem distinct_sides (x : Nat) : (.inl ((), x) : Cut Shape.pairShape Nat Nat) ≠ .inr (x, ()) :=
  Sum.inl_ne_inr

private theorem annotate_next (n m : Nat) (b : Bool) :
    [(n, b), (m, true)].map Prod.fst =
      Shape.pairShape.flatten
        (plug Prod.fst id m Shape.pairShape (.inr ((n,b), ()))) :=
  advance Prod.fst id (fun k => (k, true)) (fun _ => rfl) m Shape.pairShape (.inr ((n,b), ()))

private theorem cross_product (y : Nat) (a : Bool) :
    (step (A := Bool) (B := Nat) Shape.pairShape).toFun (.inr (a,.inl ((),y))) =
      .inr (y,.inr (a,())) := rfl

open Shape (pairShape)

private def side {X : Type} (x : X) : Bool → Cut pairShape X X
  | false => .inl ((),x)
  | true => .inr (x,())

/-- All four addresses rebuild the same data, retaining both choices in the cut. -/
private theorem nested_choices (x : Nat) (outer inner : Bool) :
    let e := chain (A := Nat) (B := Nat) pairShape pairShape
    let p := (side (x,x) outer, side x inner)
    e.invFun (e.toFun p) = p ∧
      plug id id x (pairShape.subst pairShape) (e.toFun p) = ((x,x),(x,x)) := by
  refine ⟨Equiv.left_inv _ _, ?_⟩
  refine (plug_chain (A := Nat) (B := Nat) id id x pairShape pairShape
    (side (x,x) outer) (side x inner)).trans ?_
  cases outer <;> cases inner <;> rfl

private theorem interpreted_step (y : Nat) (a : Bool) :
    after Bool.toNat id pairShape
      ((step pairShape).toFun (.inr (a,.inl ((),y)))) = (a.toNat,y) :=
  step_correct Bool.toNat id pairShape (.inr (a,.inl ((),y)))

private theorem empty_alphabet : Nat.card (Cut .leaf Empty Empty) = 1 := by simp [Cut]

private theorem two_addresses : Nat.card (Cut Shape.pairShape Unit Unit) = 2 := by
  simp [Shape.pairShape, Cut, Shape.Data]

private theorem three_cuts : Nat.card (Cut Shape.pairShape Unit Bool) = 3 := by
  have h := balance Unit Bool Shape.pairShape
  have n : Shape.pairShape.size = 2 := rfl
  rw [n, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := Unit)] at h
  norm_num at h
  omega

end Examples.Dissection
