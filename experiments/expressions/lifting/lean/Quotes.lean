import Law

namespace Quotes
open SquareKit.Author

inductive Op where
  | mix
  | unpack
  | quote

abbrev sig : Binding where
  Symbol := Op
  arity
    | .quote => 3
    | _ => 2
  binds s i := match s with
    | .mix => 0
    | .unpack => if i.val = 1 then 2 else 0
    | .quote => i.val

abbrev Term (V : Type) := Raw sig V

def value : {V : Type} → (V → Nat) → Term V → Nat
  | _, ρ, .var v => ρ v
  | _, ρ, .app .mix e =>
    2 * value (Sum.elim Fin.elim0 ρ) (e 0) + value (Sum.elim Fin.elim0 ρ) (e 1)
  | _, ρ, .app .unpack e =>
    let n := value (Sum.elim Fin.elim0 ρ) (e 0)
    value (Sum.elim (Fin.cases (n / 2) (fun _ => n % 2)) ρ) (e 1)
  | _, ρ, .app .quote e =>
    let n := value (Sum.elim Fin.elim0 ρ) (e 0)
    2 * value (Sum.elim (fun _ => n+1) ρ) (e 1) +
      value (Sum.elim (Fin.cases (n+2) (fun _ => n)) ρ) (e 2)

def action : ActionOn sig Nat
  | .mix, f =>
    let x := f 0 Fin.elim0
    x + x + f 1 Fin.elim0
  | .unpack, f =>
    let n := f 0 Fin.elim0
    f 1 (fun i => if i.val == 0 then n / 2 else n % 2)
  | .quote, f =>
    let n := f 0 Fin.elim0
    let x := f 1 (fun _ => n+1)
    x + x + f 2 (fun i => if i.val == 0 then n+2 else n)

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
      action, value, Nat.two_mul]
    · rw [ih 1, ih 0]
    · rw [ih 1, ih 0]
      congr 2
      funext i
      cases i using Fin.cases <;> rfl
    · rw [ih 2, ih 1, ih 0]
      congr 3
      funext i
      cases i using Fin.cases <;> rfl

end Quotes
