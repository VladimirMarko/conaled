import SquareKit.DependentTheoryMaps.Positions
import Mathlib.Logic.Equiv.Sum

/-! Free occurrences indexed by their observed variable and label. -/
namespace SquareKit.DependentTheoryMaps.Occurrences
open Positions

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

/-- Identify the observation at a checked external index. -/
def indexed : (xs : List A) → (i : Fin xs.length) →
    {j : Slot (xs.get i) xs // (split _ xs j).val.1.length = i.val}
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0,_⟩ => ⟨.inl ⟨rfl⟩,rfl⟩
  | _ :: xs, ⟨n+1,h⟩ =>
    let q := indexed xs ⟨n, Nat.lt_of_succ_lt_succ h⟩
    ⟨.inr q.val, congrArg Nat.succ q.property⟩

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

def inject (f : A → List B) (x : A) (b : B) :
    (xs : List A) → Slot x xs → Slot b (f x) → Origin f b xs
  | [], h => nomatch h
  | _ :: _, .inl ⟨rfl⟩ => Sum.inl
  | _ :: xs, .inr j => Sum.inr ∘ inject f x b xs j

/-- Source position followed by the position within its image. -/
def ranks (f : A → List B) (b : B) :
    (xs : List A) → Origin f b xs → Nat × Nat
  | [], h => nomatch h
  | _ :: _, .inl k => (0, (split b _ k).val.1.length)
  | _ :: xs, .inr h => Prod.map Nat.succ id (ranks f b xs h)

theorem ranks_inject (f : A → List B) (x : A) (b : B) (xs : List A)
    (j : Slot x xs) (k : Slot b (f x)) :
    ranks f b xs (inject f x b xs j k) =
      ((split x xs j).val.1.length, (split b _ k).val.1.length) := by
  induction xs with
  | nil => cases j
  | cons x' xs ih =>
    rcases j with ⟨⟨rfl⟩⟩ | j
    · rfl
    · exact congrArg (Prod.map Nat.succ id) (ih j)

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

end SquareKit.DependentTheoryMaps.Occurrences
