import Examples.InterpretationFile
import Applications.Stack.Interpretation

/-! Resolve one file and an independently named request. -/
namespace SquareKit.FiniteTheory.Translation
open FirstOrderCompiler

def index : Var Γ a → Nat
  | .here => 0
  | .there v => index v + 1

/-- Display binding by distance to the most recent binder. -/
def display {σ : Vocabulary} : Term (Op σ) Γ a → String
  | .var v => s!"#{index v}"
  | .unit => "()"
  | .pair x y => s!"({display x},{display y})"
  | .fst x => s!"fst({display x})"
  | .snd x => s!"snd({display x})"
  | .letE x y => s!"(let {display x} in {display y})"
  | .prim (.call s _) x => s!"@{s.name}({display x})"

structure Request where
  program : String
  model : String
  x : Nat
  v : Nat

structure Selection where
  job : Job
  model : Model job.n
  x : Value job.n
  v : Value job.n

def select (rs : List Row) (r : Request) : Except String Selection := do
  let j ← read rs
  unless j.name = r.program do throw s!"unknown program {r.program}"
  return ⟨j, ← fetch j.models r.model, ← value j.n r.x, ← value j.n r.v⟩

namespace Selection

def result (s : Selection) : Nat := (run s.model s.job.translated s.x s.v).val

theorem stages (s : Selection) :
    s.job.translated = Interpretation.translate s.job.second
      (Interpretation.translate s.job.first s.job.term) :=
  Interpretation.translate_compose _ _ _

theorem agrees (s : Selection) (x v : Value s.job.n) :
    run s.model s.job.translated x v =
      eval (Interpretation.pull s.job.first (Interpretation.pull s.job.second (meaning s.model)))
        s.job.term (((),x),v) := by
  rw [run_eq, stages, Interpretation.eval_translate, Interpretation.eval_translate]

end Selection

def accepts (rs : List Row) (r : Request) (text : String) (answer : Nat) : Bool :=
  match select rs r with
  | .error _ => false
  | .ok s =>
    decide (display s.job.translated = text ∧
      (eval (meaning s.model) s.job.translated (((),s.x),s.v)).val = answer)

def Selection.Guarantee (s : Selection) (text : String) (answer : Nat) : Prop :=
  s.job.translated = Interpretation.translate s.job.second
    (Interpretation.translate s.job.first s.job.term) ∧
  display s.job.translated = text ∧ s.result = answer ∧
  ∀ x v, run s.model s.job.translated x v =
    eval (Interpretation.pull s.job.first (Interpretation.pull s.job.second (meaning s.model)))
      s.job.term (((),x),v)

structure Verified (src : String) (rs : List Row) (r : Request) (text : String) (answer : Nat) :
    Prop where
  source : rows src = rs
  guarantee : match select (rows src) r with
    | .error _ => False
    | .ok s => s.Guarantee text answer

theorem verify {src : String} {rs : List Row} (r : Request) (text : String) (answer : Nat)
    (readRows : rows src = rs) (h : accepts rs r text answer = true) :
    Verified src rs r text answer := by
  refine ⟨readRows, ?_⟩
  rw [readRows]
  unfold accepts at h
  revert h
  cases select rs r with
  | error => exact fun e => False.elim (Bool.false_ne_true e)
  | ok s =>
    intro e
    have ok := of_decide_eq_true e
    refine ⟨s.stages, ok.1, ?_, s.agrees⟩
    rw [Selection.result, run_eq]
    exact ok.2

end SquareKit.FiniteTheory.Translation
