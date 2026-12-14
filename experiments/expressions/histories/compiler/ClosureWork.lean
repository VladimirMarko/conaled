import Work

namespace HistoryCost
open Branches HistoryClosures CategoricalCompiler
open HistoryCompiler (singleton pick_one)

abbrev Result := Runs × Work

def pureArg (b : Bool) : Result := (singleton b, {})

/-- Execute the continuation once per prefix success. Record history copying in the same pass. -/
def repeatBody (k : Result → Result) : Runs → Result
  | [] => ([], single)
  | a :: xs =>
    let y := k (pureArg a.2)
    let r := repeatBody k xs
    let w : Work :=
      { invokes := 1, scans := 1, pairs := y.1.length, copied := y.1.length * a.1.length }
    ((y.1.map (fun b => (a.1 ++ b.1, b.2))) ++ r.1, (w.plus y.2).plus r.2)

/-- Measured interpretation of the existing code. Variables carry no past
work in this translation. The claim below is restricted to its image. -/
def ops (event : Bool → List Bool) : {a b : Ty} → Op a b → Val Result a → Val Result b
  | _, _, .bit b, _ => (singleton b, single)
  | _, _, .emit b, _ => ([(event b, true)], single)
  | _, _, .fail, _ => ([], single)
  | _, _, .alt, (p, q) => (p.1 ++ q.1, (append p.1).plus (p.2.plus q.2))
  | _, _, .pick, (p, l, r) =>
    (switchRuns p.1 l.1 r.1, (switch p.1 l.1 r.1).plus (p.2.plus (l.2.plus r.2)))
  | _, _, .bind, (p, k) =>
    let r := repeatBody k p.1
    (r.1, p.2.plus r.2)

theorem repeat_eq (k : Result → Result) (l : Runs) :
    (repeatBody k l).1 = joinRuns l (fun b => (k (pureArg b)).1) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [repeatBody]
    dsimp only
    rw [ih]
    rfl

def Quiet (ρ : Val Result (context Γ)) (u : Slots n Γ) (v : Fin n → Bool) :=
  ∀ i, lookup (B := Result) (u i) ρ = pureArg (v i)

theorem quiet_extend {ρ : Val Result (context Γ)} {u : Slots n Γ} {v : Fin n → Bool}
    (h : Quiet ρ u v) (b : Bool) :
    Quiet (ρ, pureArg b) (add u) (extend v b) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact h i

theorem closure_eq (event : Bool → List Bool) (p : P n) (u : Slots n Γ)
    (ρ : Val Result (context Γ)) (v : Fin n → Bool) (h : Quiet ρ u v) :
    (eval (ops event) (lower p u) ρ).1 = Branches.run event p v := by
  induction p generalizing Γ with
  | read i => exact congrArg Prod.fst (h i)
  | pure | emit | fail => rfl
  | alt p q ih jh =>
    simp only [lower, eval, ops, ih u ρ v h, jh u ρ v h, Branches.run]
  | branch i p q ih jh =>
    simp only [lower, eval, ops, h i, pureArg, ih u ρ v h, jh u ρ v h, pick_one, Branches.run]
  | seq p q ih jh =>
    simp only [lower, eval, ops, ih u ρ v h, repeat_eq, Branches.run]
    exact congrArg (joinRuns _) (funext fun b => jh _ _ _ (quiet_extend h b))

def initial : {n : Nat} → (Fin n → Bool) → Val Result (context (ctx n))
  | 0, _ => ()
  | _+1, v => (initial (v ∘ Fin.succ), pureArg (v 0))

theorem quiet_initial (v : Fin n → Bool) : Quiet (initial v) (args n) v := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (v ∘ Fin.succ) i

def measureClosures (event : Bool → List Bool) (p : P n) (v : Fin n → Bool) :=
  CategoricalCompiler.run (ops event) (code p) (initial v)

theorem measure_eq (event : Bool → List Bool) (p : P n) (v : Fin n → Bool) :
    (measureClosures event p v).1 = Branches.run event p v := by
  have e := compile_sound (rawTarget Op) (rawSound (ops event)) (lower p (args n)) (initial v)
  exact (congrArg Prod.fst e).trans (closure_eq event p _ _ v (quiet_initial v))

end HistoryCost
