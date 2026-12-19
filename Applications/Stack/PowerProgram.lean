import Applications.Stack.PrimitiveCalls
import Applications.Stack.Realization

/-! Powers of scoped programs in a vocabulary containing a monoid. -/
open FirstOrderCompiler
namespace StackMachine

structure PowerProgram (P : Ty → Ty → Type) where
  point : P .unit .base
  join : P (.prod .base .base) .base

namespace PowerProgram
variable {P : Ty → Ty → Type} (m : PowerProgram P)

def times (x y : Term P Γ .base) : Term P Γ .base := .prim m.join (.pair x y)

/-- Linear substitution, including the initial unit. -/
def plug (x : Term P Γ .base) : Nat → Term P Γ .base
  | 0 => .prim m.point .unit
  | n+1 => m.times (plug x n) x

/-- The argument is in scope. Bind each smaller power before squaring it. -/
def binary (n : Nat) : Term P (.base :: Γ) .base :=
  match n with
  | 0 => .prim m.point .unit
  | 1 => .var .here
  | k+2 =>
    .letE (binary ((k+2)/2))
      (let sq := m.times (.var .here) (.var .here)
       if (k+2)%2 = 0 then sq else m.times sq (.var (.there .here)))
termination_by n

def shared (x : Term P Γ .base) : Nat → Term P Γ .base
  | 0 => .prim m.point .unit
  | 1 => x
  | n+2 => .letE x (m.binary (n+2))

section
variable {A : Type} [Monoid A] (op : {a b : Ty} → P a b → Val A a → Val A b)
  (point : op m.point () = 1) (join : ∀ x y : A, op m.join (x,y) = x * y)
include point join

theorem eval_plug (x : Term P Γ .base) (ρ : Val A (context Γ)) (n : Nat) :
    eval op (m.plug x n) ρ = (eval op x ρ : A) ^ n := by
  induction n with
  | zero => exact point.trans (pow_zero _).symm
  | succ n ih => rw [plug, times, eval, eval, join, ih, pow_succ]

theorem eval_binary (ρ : Val A (context Γ)) (x : A) (n : Nat) :
    eval op (m.binary n) (ρ,x) = x ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [binary]; exact point.trans (pow_zero _).symm
    | 1 => rw [binary]; exact (pow_one _).symm
    | k+2 =>
      rw [binary, eval, ih ((k+2)/2) (by omega)]
      dsimp only
      split
      · simp only [times, eval, join]
        change x ^ ((k+2)/2) * x ^ ((k+2)/2) = x ^ (k+2)
        rw [← pow_add]
        congr 1
        omega
      · simp only [times, eval, join]
        change x ^ ((k+2)/2) * x ^ ((k+2)/2) * x = x ^ (k+2)
        rw [← pow_add, ← pow_succ]
        congr 1
        omega

theorem eval_shared (x : Term P Γ .base) (ρ : Val A (context Γ)) (n : Nat) :
    eval op (m.shared x n) ρ = (eval op x ρ : A) ^ n := by
  match n with
  | 0 => exact point.trans (pow_zero _).symm
  | 1 => exact (pow_one _).symm
  | k+2 => exact m.eval_binary op point join ρ _ _
end

/-- The positive case is the binary method's multiplication count. At
zero we charge one call to the unit primitive. -/
def overhead (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | 1 => 0
  | k+2 => overhead ((k+2)/2) + 1 + (k+2)%2
termination_by n

open Resources.FoldCompiler (bodyCost)

private theorem binary_cost (n : Nat) (Γ : List Ty) :
    bodyCost (fun _ => 1) (m.binary (Γ := Γ) n) = overhead n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => rw [binary, overhead]; rfl
    | k+2 =>
      rw [binary, overhead, bodyCost, ih ((k+2)/2) (by omega)]
      dsimp only
      split <;> simp only [times, bodyCost] <;> omega

theorem calls_shared (x : Term P Γ .base) (n : Nat) (s : List Ty) :
    Traversal.calls (compileCode (m.shared x n) s) =
      (if n = 0 then 0 else Traversal.calls (compileCode x s)) + overhead n := by
  simp only [compileCode, Traversal.calls_compile]
  match n with
  | 0 | 1 => simp [shared, bodyCost, overhead]
  | k+2 => simp [shared, bodyCost, binary_cost]

theorem calls_plug (x : Term P Γ .base) (n : Nat) (s : List Ty) :
    Traversal.calls (compileCode (m.plug x n) s) =
      1 + n * (Traversal.calls (compileCode x s) + 1) := by
  simp only [compileCode, Traversal.calls_compile]
  induction n with
  | zero => simp [plug, bodyCost]
  | succ n ih => simp only [plug, times, bodyCost, ih, Nat.succ_mul, Nat.add_assoc]

end PowerProgram
end StackMachine
