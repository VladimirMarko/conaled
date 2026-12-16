import Starter
import Lifting

set_option autoImplicit false
set_option warningAsError true

namespace Registers
open SquareKit.Author

inductive Op where
  | mix
  | unpack

def sig : Binding := bindingSignature Op (fun _ => 2)
  (fun z i => match z with
    | .mix => 0
    | .unpack => if i = 1 then 2 else 0)

abbrev T := Raw sig
abbrev Env (V : Type) := V → Nat
abbrev Args (V : Type) (s : Op) := ∀ i, Children sig V s i
abbrev IndexOf (s : Op) := Fin (sig.arity s)
abbrev width (s : Op) (i : IndexOf s) := sig.binds s i

def reference : {V : Type} → T V → Env V → Nat
  | _, .var x, ρ => ρ x
  | _, .app .mix a, ρ =>
    2 * reference (a (0 : Fin 2)) (Sum.elim Fin.elim0 ρ) + reference (a (1 : Fin 2)) (Sum.elim Fin.elim0 ρ)
  | _, .app .unpack a, ρ =>
    let x := reference (a (0 : Fin 2)) (Sum.elim Fin.elim0 ρ)
    reference (a (1 : Fin 2)) (Sum.elim (fun i => if i.val = 0 then x / 2 else x % 2) ρ)

def action : ActionOn sig Nat
  | .mix, f =>
    let x := f (0 : Fin 2) Fin.elim0
    x + x + f (1 : Fin 2) Fin.elim0
  | .unpack, f =>
    let x := f (0 : Fin 2) Fin.elim0
    f (1 : Fin 2) (Fin.cases (motive := fun _ => Nat) (x / 2) (fun _ => x % 2))

def run (V : Type) (t : T V) (ρ : Env V) := meaningOf sig Nat action V ρ t
def ref (V : Type) (t : T V) (ρ : Env V) := reference t ρ
abbrev liftEnv {V : Type} {n : Nat} (u : Env (Fin n)) (ρ : Env V) := Sum.elim u ρ

theorem node (V : Type) (s : Op) (a : Args V s) (p q : Env V)
    (h : ∀ (i : IndexOf s) (u v : Env (Fin (width s i))), (∀ j, u j = v j) →
      run _ (a i) (liftEnv u p) = ref _ (a i) (liftEnv v q)) :
    run V (.app s a) p = ref V (.app s a) q := by
  cases s with
  | mix =>
    have left := h (0 : Fin 2) Fin.elim0 Fin.elim0 (fun _ => rfl)
    have right := h (1 : Fin 2) Fin.elim0 Fin.elim0 (fun _ => rfl)
    exact (congrArg₂ (fun x y => x+x+y) left right).trans (by
      rw [← Nat.two_mul]; rfl)
  | unpack =>
    have src := h (0 : Fin 2) Fin.elim0 Fin.elim0 (fun _ => rfl)
    let x := run _ (a (0 : Fin 2)) (liftEnv Fin.elim0 p)
    let y := ref _ (a (0 : Fin 2)) (liftEnv Fin.elim0 q)
    apply h (1 : Fin 2) (Fin.cases (motive := fun _ => Nat) (x / 2) (fun _ => x % 2))
      (fun i => if i.val = 0 then y / 2 else y % 2)
    change x = y at src
    rw [src]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp

end Registers
