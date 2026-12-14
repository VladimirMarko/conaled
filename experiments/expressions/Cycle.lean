import Examples.ExpressionLibrary
import Examples.InterpretationReplay

/-! Direct Lean control. All entries and both images are supplied by this client. -/
namespace ModelTrial
open SquareKit.Author

def step := choose 1 2 3 0
def cycle := table 0 step
def next : Arrow := mapping (up constant (root constant)) (up unary arg)
def twice : Arrow := after next next
def follow (p : Arrow) : Arrow := after p twice
def result (m : Table) (p : Arrow) := observe m (interpret p initial) 0 0

theorem original : @next = @shift := by
  funext a b p
  cases p with
  | call s h =>
    rcases List.mem_cons.mp h with rfl | t
    · rfl
    rcases List.mem_cons.mp t with rfl | z
    · rfl
    exact (List.not_mem_nil z).elim

theorem shape : interpret twice initial = advance (advance initial) := rfl

theorem distinct :
    result cycle identity = 0 ∧ result cycle (follow identity) = 2 ∧
    result cycle (follow next) = 3 := by decide +kernel

theorem changed :
    result (table 0 id) (follow identity) = 0 ∧ result (table 0 id) (follow next) = 0 := by
  decide +kernel

def revised := table 1 (choose 3 2 0 1)
def first : Arrow := mapping (up constant (root constant)) (up unary (up unary arg))

theorem orders :
    interpret (after first twice) initial = advance (advance (advance initial)) ∧
    interpret (after twice first) initial =
      advance (advance (advance (advance (advance initial)))) := ⟨rfl,rfl⟩

theorem predictions :
    result revised (after first twice) = 3 ∧
    result revised (after twice first) = 2 := by decide +kernel

/-- Both requested results survive this change of orbit. One step separates them. -/
theorem insufficient :
    let other := table 1 (choose 2 0 3 0)
    result other (after first twice) = result revised (after first twice) ∧
    result other (after twice first) = result revised (after twice first) ∧
    result other next ≠ result revised next := by
  decide +kernel

open SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation FirstOrderCompiler

/-- Compare the requested numeric observation. The row author can use different let terms. -/
def agrees (src : String) (answer : Point) : Bool :=
  match select (rows src) ⟨"begin","cycle",0,0⟩ with
  | .error _ => false
  | .ok s => (eval (meaning s.model) s.job.translated (((),s.x),s.v)).val == answer.val

theorem agrees_iff (src : String) (answer : Point) :
    agrees src answer ↔ ∃ s, select (rows src) ⟨"begin","cycle",0,0⟩ = .ok s ∧
      s.result = answer.val := by
  unfold agrees
  cases select (rows src) ⟨"begin","cycle",0,0⟩ with
  | error => simp
  | ok s => simp [Selection.result, run_eq]

theorem baseline : agrees (include_str "cycle.maps") (result cycle (follow identity)) := by
  decide +kernel

theorem forward :
    agrees (include_str "change/fg.maps") (result revised (after first twice)) := by
  decide +kernel

theorem backward :
    agrees (include_str "change/gf.maps") (result revised (after twice first)) := by
  decide +kernel

end ModelTrial
