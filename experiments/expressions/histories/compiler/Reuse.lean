import Origin

namespace HistoryCompiler
open Branches FirstOrderCompiler

def Origin.supply (u : Slots n Γ) : Origin n → Code Γ
  | .const b => .prim (.bit b) .unit
  | .slot i => u i

def supply (u : Slots n Γ) (x : Origin n) : Slots (n+1) Γ :=
  Fin.cases (x.supply u) u

theorem Pure.supply {event : Bool → List Bool} {ρ : Val Runs (context Γ)}
    {u : Slots n Γ} {v : Fin n → Bool} (h : Pure event ρ u v) (x : Origin n) :
    Pure event ρ (HistoryCompiler.supply u x) (extend v (x.bit v)) := by
  intro i
  cases i using Fin.cases with
  | zero => cases x with
    | const => rfl
    | slot i => exact h i
  | succ i => exact h i

/-- Store both lists. Both arms of pick point at the one body result. -/
def share (p q : Code Γ) : Code Γ :=
  .letE (.pair p q) (HistoryCompiler.bind (.fst (.var .here))
    (.snd (.var .here)) (.snd (.var .here)))

/-- Keep both specializations only at binds without a proved common origin. -/
def reuse : {n : Nat} → P n → Slots n Γ → Code Γ
  | _, .pure b, _ => .prim (.bit b) .unit
  | _, .read i, u => u i
  | _, .emit b, _ => .prim (.emit b) .unit
  | _, .fail, _ => .prim .fail .unit
  | _, .alt p q, u => .prim .alt (.pair (reuse p u) (reuse q u))
  | _, .branch i p q, u => HistoryCompiler.bind (u i) (reuse p u) (reuse q u)
  | _, .seq p q, u =>
    match predict p with
    | .empty => .prim .fail .unit
    | .fixed x => share (reuse p u) (reuse q (supply u x))
    | .unknown => HistoryCompiler.bind (reuse p u) (reuse q (add u false)) (reuse q (add u true))

theorem common (p : Runs) (k : Bool → Runs) (b : Bool) (h : ∀ e ∈ p, e.2 = b) :
    switchRuns p (k b) (k b) = joinRuns p k := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    have e := h a List.mem_cons_self
    have r := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    unfold switchRuns joinRuns at *
    simp only [ite_self] at r
    simp only [List.flatMap_cons, e, ite_self, r]

theorem reuse_eq (event : Bool → List Bool) (p : P n) (u : Slots n Γ)
    (ρ : Val Runs (context Γ)) (v : Fin n → Bool) (h : Pure event ρ u v) :
    eval (operations event) (reuse p u) ρ = run event p v := by
  induction p with
  | pure | emit | fail => rfl
  | read i => exact h i
  | alt p q ih jh => simp only [reuse, eval, operations, ih u v h, jh u v h, run]
  | branch i p q ih jh =>
    simp only [reuse, HistoryCompiler.bind, eval, operations, h i, ih u v h, jh u v h, pick_one, run]
  | seq p q ih jh =>
    rw [reuse, run]
    cases e : predict p with
    | empty =>
      have z : run event p v = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y m
        have a := predicted event p v m
        rw [e] at a
        exact a
      rw [z]
      rfl
    | fixed x =>
      dsimp only [share, HistoryCompiler.bind, eval, lookup, operations]
      rw [ih _ _ h, jh _ _ (h.supply x)]
      apply common _ (fun b => run event q (extend v b)) (x.bit v)
      intro y m
      have a := predicted event p v m
      rw [e] at a
      exact a
    | unknown =>
      simp only [HistoryCompiler.bind, eval, operations, ih u v h, jh _ _ (h.add_bit false),
        jh _ _ (h.add_bit true)]
      exact Branches.split _ (fun b => run event q (extend v b))

theorem stack_reuse (event : Bool → List Bool) (p : P n) (v : Fin n → Bool)
    (s : List Ty) (z : StackMachine.Stack Runs s) :
    StackMachine.run (operations event)
      ((compile (StackMachine.target Op (operations event)) (reuse p (args n))).code s) (env v, z) =
      (run event p v, z) := by
  rw [StackMachine.compile_correct, reuse_eq event p _ _ v (pure_env event v)]

end HistoryCompiler
