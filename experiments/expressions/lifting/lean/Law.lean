import Starter

namespace Registers
open SquareKit.Author

inductive Op where
  | mix
  | unpack

abbrev sig : Binding where
  Symbol := Op
  arity _ := 2
  binds s i := match s with
    | .mix => 0
    | .unpack => if i.val = 1 then 2 else 0

abbrev Term (V : Type) := Raw sig V

def value : {V : Type} → (V → Nat) → Term V → Nat
  | _, ρ, .var v => ρ v
  | _, ρ, .app .mix e =>
    2 * value (Sum.elim Fin.elim0 ρ) (e 0) + value (Sum.elim Fin.elim0 ρ) (e 1)
  | _, ρ, .app .unpack e =>
    let n := value (Sum.elim Fin.elim0 ρ) (e 0)
    value (Sum.elim (Fin.cases (n / 2) (fun _ => n % 2)) ρ) (e 1)

def action : ActionOn sig Nat
  | .mix, f =>
    let x := f 0 Fin.elim0
    x + x + f 1 Fin.elim0
  | .unpack, f =>
    let n := f 0 Fin.elim0
    f 1 (fun i => if i.val == 0 then n / 2 else n % 2)

def run {V : Type} (ρ : V → Nat) : Term V → Nat :=
  meaningOf sig Nat action V ρ

theorem agree {V : Type} (t : Term V) (ρ : V → Nat) :
    run ρ t = value ρ t := by
  unfold run meaningOf
  induction t with
  | var => rfl
  | app s e ih =>
    unfold interpretOp at ih ⊢
    cases s <;> simp only [SquareKit.DependentPairJudgments.Contextual.Algebra.eval,
      action, value, Nat.two_mul] <;> rw [ih 1, ih 0]
    congr 2
    funext i
    cases i using Fin.cases <;> rfl

end Registers
