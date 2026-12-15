import Unary
import Examples.MissingInverse

namespace MissingInverse
open FirstOrderCompiler FirstOrderCompiler.Representation FinitePower Capability
open SquareKit.Author AuthorText

abbrev C := Code Symbol pairCtx

def inverseCode (k : Nat) : Ops Partial.profile C :=
  Partial.ops C (Interpretation.plug (candidate k))

def multiply (x y : C) : C := .prim .join (.pair x y)

def program (k : Nat) (t : user_Term) :=
  lower (n := Partial.profile) Partial.tag multiply (inverseCode k)
    (.fst (.var .here)) (.snd (.var .here)) t

variable {G : Type} [Group G]

theorem respects (k : Nat) (h : ∀ x : G, x ^ (k+1) = 1) (x y : G) :
    Respects (n := Partial.profile) (inverseCode k) (Partial.ops G Inv.inv)
      (read ops (Γ := pairCtx) ((), x, y)) := by
  intro _ v w f
  change eval ops (Interpretation.plug (candidate k) (v ⟨0, Nat.zero_lt_succ _⟩)) ((), x, y) = (w ⟨0, Nat.zero_lt_succ _⟩)⁻¹
  rw [Interpretation.plug, Term.Sub.eval_substitution, Term.Sub.pull_pair]
  change eval ops (candidate k) ((), read ops (Γ := pairCtx) ((), x, y) (v ⟨0, Nat.zero_lt_succ _⟩)) = _
  rw [f]
  exact implements k _ (h _)

theorem installed (k : Nat) (h : ∀ x : G, x ^ (k+1) = 1) (x y : G)
    (t : user_Term) (s : Tail) (z : StackMachine.Stack G s) :
    StackMachine.run ops ((compile (StackMachine.target _ (ops (A := G))) (program k t)).code s)
      (((), x, y), z) = (fold (n := Partial.profile) Partial.tag (· * ·) (Partial.ops G Inv.inv) x y t, z) :=
  executes (n := Partial.profile) (P := Symbol) (Γ := pairCtx) Partial.tag
    (lawful Partial.smaller) multiply (inverseCode k) (.fst (.var .here)) (.snd (.var .here))
    t ops ((), x, y) (· * ·) (Partial.ops G Inv.inv) (fun _ _ => rfl) (respects k h x y) s z

theorem capture (k : Nat) (h : ∀ x : G, x ^ (k+1) = 1) (x y : G)
    (s : Tail) (z : StackMachine.Stack G s) :
    StackMachine.run ops ((compile (StackMachine.target _ (ops (A := G))) (program k user_capture)).code s)
      (((), x, y), z) = (y⁻¹ * x⁻¹, z) :=
  installed k h x y user_capture s z

def observed (k : Nat) (a b : Nat) :=
  StackMachine.run ops
    ((compile (StackMachine.target _ (ops (A := Cycle 1))) (program k user_capture)).code [.base])
    (((), step 1 a, step 1 b), (step 1 2, ()))

example : observed 2 1 0 = (step 1 2, (step 1 2, ())) := by decide
example : observed 1 1 0 ≠ (step 1 2, (step 1 2, ())) := by decide

example : ¬ ∀ x : Cycle 1, x ^ (1+1 : Nat) = 1 := by
  intro h
  exact different 1 (eq_inv_of_mul_eq_one_left ((pow_succ _ 1).symm.trans (h _)))

theorem cube : ∀ x : Cycle 1, x ^ (2+1 : Nat) = 1 := by decide
end MissingInverse
