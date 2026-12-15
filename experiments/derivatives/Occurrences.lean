import SquareKit.DependentTheoryMaps.Positions
import Mathlib.Logic.Equiv.Sum

/-! Free occurrences indexed by their observed variable and label. -/
namespace Occurrences
open SquareKit.DependentTheoryMaps
open SquareKit.DependentTheoryMaps.Positions

variable {A B : Type}

/-- Unary indices. The equality at the selected position fixes its observation. -/
@[reducible] def Slot (a : A) : List A → Type
  | [] => Empty
  | x :: xs => PLift (x = a) ⊕ Slot a xs

/-- The number of skipped heads fixes the split, even among duplicates. -/
def split (a : A) : (xs : List A) → Slot a xs →
    {p : List A × List A // xs = p.1 ++ a :: p.2}
  | [], h => nomatch h
  | _ :: xs, .inl ⟨rfl⟩ => ⟨([],xs),rfl⟩
  | x :: xs, .inr h =>
    let q := split a xs h
    ⟨(x :: q.val.1, q.val.2), congrArg (x :: ·) q.property⟩

example (a : A) : (split a [a,a] (.inr (.inl ⟨rfl⟩))).val = ([a],[]) := rfl

def append (a : A) (ys : List A) :
    (xs : List A) → Slot a (xs ++ ys) ≃ Slot a xs ⊕ Slot a ys
  | [] => {
      toFun := Sum.inr
      invFun := Sum.elim Empty.elim id
      left_inv := fun _ => rfl
      right_inv := by rintro (h|x); cases h; rfl }
  | x :: xs =>
    (Equiv.sumCongr (Equiv.refl (PLift (x = a))) (append a ys xs)).trans
      (Equiv.sumAssoc _ _ _).symm

/-- The outer index selects the source site, the inner index its image site. -/
@[reducible] def Origin (f : A → List B) (b : B) : List A → Type
  | [] => Empty
  | x :: xs => Slot b (f x) ⊕ Origin f b xs

def flatten (f : A → List B) (b : B) :
    (xs : List A) → Slot b (xs.flatMap f) ≃ Origin f b xs
  | [] => Equiv.refl _
  | x :: xs =>
    (append b (xs.flatMap f) (f x)).trans
      (Equiv.sumCongr (Equiv.refl _) (flatten f b xs))

variable {S : Signature} {V W R : Type}

/-- The output index and its origin carry the very same labelled free use. -/
def substitution (a : Labels S R) (r : R) (t : Expr S V) (σ : V → Expr S W) (b : W × R) :
    Slot b (uses a r (Expr.subst σ t)) ≃
      Origin (fun p : V × R => uses a p.2 (σ p.1)) b (uses a r t) := by
  rw [uses_subst]
  exact flatten _ _ _

/-- Empty images cannot supply a selected site. -/
example (b : B) (x : A) (c : Origin (fun _ => []) b [x]) : False := by
  rcases c with h|h <;> cases h

private def binary : Signature := ⟨Unit, fun _ => 2, fun _ _ => 1⟩
private def twice : Expr binary Unit := .app () fun _ => .var (.inr ())
private def labels : Labels binary Nat := fun _ _ => 7

example : uses labels 0 (Expr.subst (fun _ => twice) twice) =
    [((),7), ((),7), ((),7), ((),7)] := by rfl

example : uses labels 0 (.app () fun _ => .var (.inl ⟨0, by decide +revert⟩) : Expr binary Unit) = [] := by rfl

example : uses labels 0 (Expr.subst (fun x => .var x) twice) =
    [((),7), ((),7)] := by rfl

/-- The third equal output came from the first use at the second site. -/
example : (flatten (fun _ : Unit => [7,7]) 7 [(),()]).toFun
    (.inr (.inr (.inl ⟨rfl⟩))) = .inr (.inl (.inl ⟨rfl⟩)) := rfl

example : Nonempty (Slot ((), 7) (uses labels 0 (Expr.subst (fun _ => twice) twice))) :=
  ⟨(substitution labels 0 twice (fun _ => twice) ((), 7)).invFun
    (.inr (.inl (.inl ⟨rfl⟩)))⟩

#print axioms substitution
end Occurrences
