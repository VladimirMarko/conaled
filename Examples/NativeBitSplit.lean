import Examples.NativeBitValues

/-! Interpret the eliminator directly on the same trees as the projections.
The branch has two slots even though its typing premise has two successive
context extensions. -/
namespace SquareKit.NativeBit.Semantics.Split
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual
open Algebra (push)
open Elimination (S pack split instantiate)

def slots (x y : D) (i : Fin 2) : D := if i.val = 0 then x else y

def unpack (p : D) := slots (first p) (second p)

theorem rebuild {p A : D} {B : D → D} (hp : Has p (product A B)) :
    mk (first p) (second p) = p := by
  cases p with
  | inl v => cases v <;> first | rfl | contradiction
  | inr => contradiction

variable (F : Family)

def operation : (s : EliminationSymbol) →
    ((i : Fin s.bindings.length) → (Fin (s.bindings.get i) → D) → D) → D
  | .S, a => product (a 0 Fin.elim0) (fun x => a 1 (fun _ => x))
  | .pack, a => mk (a 2 Fin.elim0) (a 3 Fin.elim0)
  | .split, a => a 3 (unpack (a 4 Fin.elim0))
  | .declaration sym, a => declaration F sym a

def model : Algebra eliminationSignature D := ⟨operation F, IsType, Has⟩

variable {V : Type} (ρ : V → D)

theorem eval_zero (t : EExpr V) :
    (model F).eval (Sum.elim Fin.elim0 ρ) (zero t) = (model F).eval ρ t :=
  (model F).rename _ _ _

theorem eval_S (A : EExpr V) (B : EExpr (Fin 1 ⊕ V)) :
    (model F).eval ρ (S A B) = product ((model F).eval ρ A)
      (fun x => (model F).eval (push ρ x) B) :=
  congrArg (fun a => product a (fun x => (model F).eval (push ρ x) B)) (eval_zero F ρ A)

theorem eval_pack (A : EExpr V) (B : EExpr (Fin 1 ⊕ V)) (a b : EExpr V) :
    (model F).eval ρ (pack A B a b) =
      mk ((model F).eval ρ a) ((model F).eval ρ b) :=
  congrArg₂ mk (eval_zero F ρ a) (eval_zero F ρ b)

theorem eval_split (A : EExpr V) (B C : EExpr (Fin 1 ⊕ V)) (e : EExpr (Fin 2 ⊕ V))
    (p : EExpr V) :
    (model F).eval ρ (split A B C e p) =
      (model F).eval (Sum.elim (unpack ((model F).eval ρ p)) ρ) e :=
  congrArg (fun x => (model F).eval (Sum.elim (unpack x) ρ) e) (eval_zero F ρ p)

theorem eval_nested (e : EExpr (Fin 2 ⊕ V)) (x y : D) :
    (model F).eval (push (push ρ x) y) (Expr.rename flattenToNested e) =
      (model F).eval (Sum.elim (slots x y) ρ) e := by
  rw [Algebra.rename]
  congr 1
  funext v
  cases v with
  | inl i => fin_cases i <;> rfl
  | inr => rfl

theorem eval_motive (A : EExpr V) (B C : EExpr (Fin 1 ⊕ V)) (x y : D) :
    (model F).eval (push (push ρ x) y) (branchType A B C) =
      (model F).eval (push ρ (mk x y)) C := by
  rw [branchType, Algebra.inst, branchPair, eval_pack, Algebra.rename]
  congr 1
  funext v
  cases v <;> rfl

theorem eval_branchAt (e : EExpr (Fin 2 ⊕ V)) (a b : EExpr V) :
    (model F).eval ρ (branchAt e a b) =
      (model F).eval (Sum.elim (slots ((model F).eval ρ a) ((model F).eval ρ b)) ρ) e := by
  rw [branchAt, Algebra.subst]
  congr 1
  funext v
  cases v with
  | inl i => fin_cases i <;> rfl
  | inr => rfl

end SquareKit.NativeBit.Semantics.Split
