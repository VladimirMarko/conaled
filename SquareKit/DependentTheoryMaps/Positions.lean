import SquareKit.DependentTheoryMaps
import Mathlib.Data.List.FinRange

/-! Ordered free occurrences labelled by their immediate argument position. -/
namespace SquareKit.DependentTheoryMaps

namespace Positions
variable {S : Signature} {V W X R : Type} {n : Nat}

abbrev Labels (S : Signature) (R : Type) := (s : S.Symbol) → Fin (S.arity s) → R

def under (f : V → R → List X) : Fin n ⊕ V → R → List X
  | .inl _, _ => []
  | .inr v, r => f v r

def collect (a : Labels S R) : {V : Type} → (V → R → List X) → R → Expr S V → List X
  | _, f, r, .var x => f x r
  | _, f, _, .app s xs =>
    (List.finRange (S.arity s)).flatMap (fun i => collect a (under f) (a s i) (xs i))

/-- Traversal order is child order. Bound slots drop out, repeated uses remain. -/
def uses (a : Labels S R) (r : R) (t : Expr S V) := collect a (fun v b => [(v,b)]) r t

theorem rename (a : Labels S R) (r : R) (t : Expr S V) (f : V → W) (k : W → R → List X) :
    collect a k r (Expr.rename f t) = collect a (k ∘ f) r t := by
  induction t generalizing W r with
  | var => rfl
  | app s xs ih =>
    simp only [Expr.rename,collect,ih]
    congr 1
    funext i
    have eq : under k ∘ Sum.map (id : Fin (S.binds s i) → _) f = under (k ∘ f) := by
      funext x
      cases x <;> rfl
    rw [eq]

theorem subst (a : Labels S R) (r : R) (t : Expr S V) (σ : V → Expr S W)
    (k : W → R → List X) :
    collect a k r (Expr.subst σ t) = collect a (fun x c => collect a k c (σ x)) r t := by
  induction t generalizing W r with
  | var => rfl
  | app s xs ih =>
    simp only [Expr.subst,collect,ih]
    congr 1
    funext i
    congr 1
    funext x c
    cases x with
    | inl => rfl
    | inr => exact rename a c _ Sum.inr (under k)

theorem collect_eq (a : Labels S R) (r : R) (t : Expr S V) (k : V → R → List X) :
    collect a k r t = (uses a r t).flatMap (fun p => k p.1 p.2) := by
  induction t generalizing X r with
  | var => simp [uses,collect]
  | app s xs ih =>
    simp only [uses,collect,List.flatMap_assoc]
    congr 1
    funext i
    rw [ih,ih (k := under (fun v b => [(v,b)]))]
    simp only [List.flatMap_assoc]
    congr 1
    funext p
    rcases p with ⟨i|v,b⟩ <;> simp [under]

theorem uses_subst (a : Labels S R) (r : R) (t : Expr S V) (σ : V → Expr S W) :
    uses a r (Expr.subst σ t) =
      (uses a r t).flatMap (fun p => uses a p.2 (σ p.1)) :=
  (subst a r t σ _).trans (collect_eq a r t _)

end Positions
end SquareKit.DependentTheoryMaps
