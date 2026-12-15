import SquareKit.FinitaryTerm

namespace UnaryBody
open SquareKit

abbrev Branch (V : Type) := FinitaryTerm Unit (fun _ => 2) V

def fold (op : Bool → Bool → Bool) (ρ : V → Bool) (t : Branch V) :=
  t.fold (fun _ v => op (v 0) (v 1)) ρ

theorem idempotent (op : Bool → Bool → Bool) (h : ∀ b, op b b = b)
    (ρ : Unit → Bool) (t : Branch Unit) :
    fold op ρ t = ρ () := by
  induction t with
  | leaf x => rfl
  | node op' xs ih =>
    exact (congrArg₂ op (ih 0) (ih 1)).trans (h _)

theorem diagonal (ρ : Unit → Bool) (t : Branch Unit) :
    fold (· && ·) ρ t = fold (· || ·) ρ t :=
  (idempotent _ (by decide) ρ t).trans (idempotent _ (by decide) ρ t).symm

def two : Branch Bool := .node () fun i => .leaf (i.val == 1)

private theorem off_diagonal : fold (· && ·) id two ≠ fold (· || ·) id two := by decide

end UnaryBody
