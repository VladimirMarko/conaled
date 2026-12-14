import Std

/-! A direct control for sequencing Boolean experiments. Only successful
histories survive. False marks a private event, true a public event. -/
namespace Branches

abbrev Runs := List (List Bool × Bool)

def joinRuns (p : Runs) (k : Bool → Runs) : Runs :=
  p.flatMap fun x => (k x.2).map fun y => (x.1 ++ y.1, y.2)

def switchRuns (p l r : Runs) := joinRuns p (fun b => if b then r else l)

theorem split (p : Runs) (k : Bool → Runs) :
    switchRuns p (k false) (k true) = joinRuns p k := by
  have h : (fun b : Bool => if b then k true else k false) = k := by
    funext b
    cases b <;> rfl
  unfold switchRuns
  rw [h]

def hide (p : Runs) : Runs := p.map fun x => (x.1.filter id, x.2)

theorem distribute (p : Runs) (k : Bool → Runs) :
    hide (joinRuns p k) = joinRuns (hide p) (fun b => hide (k b)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [joinRuns, hide, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_map, Function.comp_def, List.filter_append] at *
    rw [ih]

private def sample : Runs := [([false], false), ([], true), ([], true)]
def onePublic : Runs := [([true], true)]
example : hide (switchRuns sample onePublic onePublic) = [([true], true), ([true], true), ([true], true)] := by decide
example : switchRuns sample [] onePublic = [([true], true), ([true], true)] := by decide
example : hide [([false,true],true)] = hide onePublic ∧ [([false,true],true)] ≠ onePublic := by decide

theorem no_recovery : ¬ ∃ f : Runs → Runs, ∀ p, f (hide p) = p := by
  rintro ⟨f,h⟩
  have e : [([false,true],true)] = onePublic := (h [([false,true],true)]).symm.trans (h onePublic)
  exact (by decide : [([false,true],true)] ≠ onePublic) e

/-- The number of Boolean slots in scope indexes each computation. -/
inductive P : Nat → Type where
  | read : Fin n → P n
  | pure : Bool → P n
  | emit : Bool → P n
  | fail : P n
  | alt : P n → P n → P n
  | branch : Fin n → P n → P n → P n
  | seq : P n → P (n+1) → P n

def extend (v : Fin n → Bool) (b : Bool) : Fin (n+1) → Bool := Fin.cases b v

def run (event : Bool → List Bool) : P n → (Fin n → Bool) → Runs
  | .read i, v => [([],v i)]
  | .pure b, _ => [([],b)]
  | .emit b, _ => [(event b,true)]
  | .fail, _ => []
  | .alt p q, v => run event p v ++ run event q v
  | .branch i p q, v => if v i then run event q v else run event p v
  | .seq p q, v => joinRuns (run event p v) fun b => run event q (extend v b)

def full (b : Bool) := [b]
def visible (b : Bool) := if b then [true] else []

theorem preserves (p : P n) (v : Fin n → Bool) :
    hide (run full p v) = run visible p v := by
  induction p with
  | read | pure | fail => rfl
  | emit b => cases b <;> rfl
  | alt p q ih jh =>
    simp only [run, hide, List.map_append] at *
    rw [ih, jh]
  | branch i p q ih jh => simp only [run]; split <;> first | apply ih | apply jh
  | seq p q ih jh => simp only [run, distribute, ih, jh]

example : run full (.seq (.pure false) (.seq (.pure true) (.read 1)) : P 0) Fin.elim0 =
    [([],false)] := by decide +kernel

def blocked : P 0 := .seq (.alt (.pure false) (.pure true)) (.branch 0 .fail (.emit true))
example : run full blocked Fin.elim0 = onePublic := by decide +kernel

example : run visible blocked Fin.elim0 = onePublic := by
  rw [← preserves]
  decide +kernel

def both : Runs := [([],false),([],true)]
def onlyFirst : Runs := [([],false)]

/-- Pruning a prefix before evaluating its continuation loses a result. -/
theorem early_pruning : both.take 1 = onlyFirst.take 1 ∧
    (switchRuns both [] onePublic).take 1 ≠ (switchRuns onlyFirst [] onePublic).take 1 := by decide
end Branches
