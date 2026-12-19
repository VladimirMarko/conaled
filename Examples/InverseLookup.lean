import Applications.Languages.FiniteReadout
import SquareKit.FirstOrderInterpretation
import Examples.InverseSpecialization

/-! Ask for a left inverse by its equation. Once the lookup passes,
install it or the ordinary group inverse behind the same instruction. -/
namespace InverseLookup
open InverseSpecialization FiniteReadout

variable (G : Type) [Group G] [DecidableEq G]

abbrev Allowed (x y : G) := y*x = 1

def learn (xs : List G) := derive xs id (Allowed G) xs (1 : G)

omit [DecidableEq G] in
theorem replay {xs : List G} (full : ∀ x, x ∈ xs) (f : G → G)
    (ok : Fits xs id (Allowed G) f) (x : G) : f x = x⁻¹ :=
  eq_inv_of_mul_eq_one_left (ok x (full x))

theorem total {xs : List G} (full : ∀ x, x ∈ xs) :
    Fits xs id (Allowed G) (read (learn G xs) 1) :=
  complete _ _ _ _ _ (f := fun x => x⁻¹) (fun x _ => inv_mul_cancel x)
    (fun _ _ => full _)

def inputs : List (Fin 4) := [0,1,2,3]
def unchanged : List (Fin 4 × Fin 4) := [(0,0),(1,1),(2,2),(3,3)]
def updated : List (Fin 4 × Fin 4) := [(0,0),(1,3),(2,2),(3,1)]

theorem full_inputs : ∀ x, x ∈ inputs := by decide

abbrev Accepts (A : Type) [Group A] [DecidableEq A] (xs : List A) (table : List (A × A)) :=
  Fits xs id (Allowed A) (read table 1)

example : letI := xorGroup
          learn (Fin 4) inputs = unchanged ∧ Accepts (Fin 4) inputs unchanged := by decide

example : letI := cycleGroup
          learn (Fin 4) inputs = updated ∧ Accepts (Fin 4) inputs updated ∧
            ¬ Accepts (Fin 4) inputs unchanged := by decide

def square (x : G) := x*x

omit [DecidableEq G] in
theorem square_loss {xs : List G} (a b : G) (ha : a ∈ xs) (hb : b ∈ xs)
    (same : a*a = b*b) (diff : a ≠ b) (f : G → G) :
    ¬ Fits xs (fun x => x*x) (Allowed G) f := by
  refine obstruction _ _ _ ha hb same ?_ f
  intro y h h'
  exact diff (mul_left_cancel (show y*a = y*b from h.trans h'.symm))

section
local instance : Group (Fin 4) := cycleGroup

example : ∀ f, ¬ Fits inputs (square (Fin 4)) (Allowed (Fin 4)) f := by
  exact square_loss (Fin 4) (xs := inputs) 1 3 (by decide) (by decide) (by decide) (by decide)

end

open FirstOrderCompiler StackMachine FinitePower Interpretation

inductive Extended : Ty → Ty → Type where
  | basic : Symbol a b → Extended a b
  | invert : Extended .base .base

def embed : Interpretation Symbol Extended := fun p => .prim (.basic p) (.var .here)

variable {G : Type} [Group G]

def execute (f : G → G) : {a b : Ty} → Extended a b → Val G a → Val G b
  | _, _, .basic p => ops p
  | _, _, .invert => f

def usingInverse (x : Term Symbol Γ .base) : Term Extended Γ .base :=
  .prim .invert (translate embed x)

theorem dispatch (f : G → G) (x : Term Symbol Γ .base)
    (ρ : Val G (context Γ)) (s : List Ty) (z : Stack G s) :
    run (execute f) (compileCode (usingInverse x) s) (ρ,z) = (f (eval ops x ρ),z) := by
  rw [compileCode_correct, usingInverse, eval, eval_translate]
  rfl

theorem direct (x : Term Symbol Γ .base) (ρ : Val G (context Γ)) (s : List Ty)
    (z : Stack G s) :
    run (execute (fun y : G => y⁻¹)) (compileCode (usingInverse x) s) (ρ,z) =
      ((eval ops x ρ : G)⁻¹,z) :=
  dispatch _ x ρ s z

theorem use_table {xs : List G} (full : ∀ x, x ∈ xs) (f : G → G)
    (ok : FiniteReadout.Fits xs id (Allowed G) f) (x : Term Symbol Γ .base)
    (ρ : Val G (context Γ)) (s : List Ty) (z : Stack G s) :
    run (execute f) (compileCode (usingInverse x) s) (ρ,z) = ((eval ops x ρ : G)⁻¹,z) := by
  rw [dispatch, replay G full f ok]

example : (Assembly.estimate (usingInverse argument)).size = 29 := by decide

theorem calls (s : List Ty) :
    StackMachine.Traversal.calls (compileCode (usingInverse argument) s) = 3 := by
  rw [compileCode, StackMachine.Traversal.calls_compile]
  rfl

section
local instance : Group (Fin 4) := cycleGroup

theorem checked_run (x : Term Symbol Γ .base) (ρ : Val (Fin 4) (context Γ))
    (s : List Ty) (z : Stack (Fin 4) s) :
    run (execute (FiniteReadout.read updated 0)) (compileCode (usingInverse x) s) (ρ,z) =
      ((eval ops x ρ : Fin 4)⁻¹,z) :=
  use_table full_inputs _ (by decide) x ρ s z

example :
    run (execute (FiniteReadout.read updated 0))
      (compileCode (usingInverse (.var .here : Term Symbol [.base] .base)) []) (((),1),()) =
        (3,()) := by rfl

end
end InverseLookup
