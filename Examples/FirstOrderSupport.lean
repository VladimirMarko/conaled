import SquareKit.FirstOrderSupport
import Applications.Stack.PrimitiveCalls

/-! A sharing cost of eliminating unavailable operations by reification. -/
namespace FirstOrderCompiler.Support.Example
open Representation Resources.FoldCompiler

inductive Op : Ty → Ty → Type where
  | pairOp : Op (.prod .base .base) .base
  | pointOp : Op .unit .base

def policy : Policy Op
  | _, _, .pairOp => true
  | _, _, .pointOp => false

abbrev SmallOp := Allowed policy
abbrev T := Term SmallOp [.base] .base

def combine {Γ} (x y : Term SmallOp Γ .base) : Term SmallOp Γ .base :=
  .prim ⟨.pairOp,rfl⟩ (.pair x y)

def shared : Nat → T
  | 0 => .var .here
  | n+1 => .letE (shared n) (combine (.var .here) (.var .here))

def tree : Nat → T
  | 0 => .var .here
  | n+1 => combine (tree n) (tree n)

def original (n : Nat) := Interpretation.translate (includeOp policy) (shared n)

theorem retains (n : Nat) : literal policy (original n) = some (shared n) :=
  literal_include policy (shared n)

def withDead (n : Nat) : Term Op [.base] .base :=
  .fst (.pair (original n) (.prim .pointOp .unit))

theorem rejected (n : Nat) : literal policy (withDead n) = none := by
  simp [withDead,literal,policy]

theorem simulation (n : Nat) :
    eval (partialOp policy (syntaxOp (Γ := [.base]))) (original n) ((),some (.var .here)) =
      some (tree n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let step : Term SmallOp [.base,.base] .base := combine (.var .here) (.var .here)
    let f : Option T → Option T := fun t =>
      eval (partialOp policy syntaxOp) (Interpretation.translate (includeOp policy) step)
        (((),some (.var .here)),t)
    exact congrArg f ih

theorem expands (n : Nat) : reduce policy (withDead n) = some (tree n) := by
  exact congrArg (Option.map (assemble (P := SmallOp) (Γ := [.base]) .base)) (simulation n)

theorem linear (n : Nat) : bodyCost (fun _ => 1) (shared n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem exponential (n : Nat) : bodyCost (fun _ => 1) (tree n) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bodyCost (fun _ => 1) (tree n) + bodyCost (fun _ => 1) (tree n) + 1 + 1 = _
    rw [Nat.pow_succ,← ih,Nat.mul_two]
    omega

/-- The costly tree is optional. A compact implementation exists even when
the literal route fails on the discarded point. -/
theorem alternative (n : Nat) : Implements policy (withDead n) (shared n) := by
  intro X g x
  exact exact_implementation policy (original n) (shared n) rfl X g x

theorem admitted (n : Nat) : check policy (withDead n) = true :=
  (check_iff policy _).mpr ((exists_iff policy _).mp ⟨_,alternative n⟩)

open StackMachine

theorem dispatches {X : Type} (g : Algebra SmallOp X) (n : Nat) (s : List Ty) :
    Traversal.calls ((compile (target _ g) (shared n)).code s) = n ∧
    Traversal.calls ((compile (target _ g) (tree n)).code s) + 1 = 2 ^ n := by
  rw [Traversal.calls_compile, Traversal.calls_compile]
  exact ⟨linear n,exponential n⟩

end FirstOrderCompiler.Support.Example
