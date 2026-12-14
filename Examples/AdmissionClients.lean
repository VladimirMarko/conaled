import Examples.TheoryAdmission
import Examples.TheoryDisplay

/-! Direct controls for admission.theory. The new environment can be
legal even if its selected element no longer fits the original fiber. -/
namespace SquareKit.FiniteTheory.AdmissionClients
open FirstOrderCompiler AsDisplay

def symbols : Vocabulary := [⟨"step", .unary⟩, ⟨"reset", .nullary⟩]
def dawn : Model 2 := [("step", [1,2,2]), ("reset", [0])]
def day : Model 2 := [("step", [2,2,2]), ("reset", [0])]
def dusk : Model 2 := [("step", [1,1,2]), ("reset", [0])]

def k (x : Value 2) := x.val + 1
theorem small (x : Value 2) : k x ≤ 2 + 1 := x.isLt

def keep : Program symbols := .var .here
def step : Program symbols :=
  .prim (.call ⟨"step", .unary⟩ (by decide)) (.var (.there .here))

def grow : Change symbols := ⟨step, step⟩
def lower : Change symbols :=
  ⟨.var (.there .here), .prim (.call ⟨"reset", .nullary⟩ (by decide)) .unit⟩

def path : Query 2 symbols :=
  ⟨⟨"awake", "dawn", ["day"], "dusk"⟩, [0,1,1], dawn, [day], dusk, k, keep⟩

theorem pipeline : path.Pipeline := by decide +kernel

example : path.Guarantee := pipeline.guarantee
example : Closed k day keep := (path.pipeline_iff.mp pipeline).2 day (by simp [path])

theorem closed : Closed k dawn keep := (path.pipeline_iff.mp pipeline).1.2.1

theorem growth : grow.Valid k dawn := by decide +kernel
theorem reset : lower.Valid k dawn := by decide +kernel

example : path.Across grow := by decide +kernel

example : Closed k dawn (substitute keep lower.state lower.pick) := by
  apply reset.restrict closed
  intro x v _
  rw [run_eq]
  exact Nat.le_refl _

theorem old_bound_fails : ¬ Closed k dawn (substitute keep grow.state grow.pick) := by
  intro h
  exact Nat.lt_irrefl 1 (h 0 0 (by decide))

example : (run dawn (substitute keep grow.state grow.pick) 0 0).val <
    k (run dawn grow.state 0 0) :=
  growth.reindex closed _ _ (by decide)

example : (observe small closed 2 1 (by decide)).1 = 3 ∧
    (observe small closed 2 1 (by decide)).2.val = 1 := by
  have h := result small closed 2 1 (by decide)
  rw [run_eq] at h
  exact h

example : ((sectionOf small closed).reindex (asMap small growth)).observe
    (point symbols dawn 0 0 (by decide)) = ⟨2, 1⟩ := by
  rw [reindex]
  rfl

/-- Starting at (1,1), grow produces (2,2), then lower keeps the
new state but replaces the pick by zero. Neither step alone suffices. -/
example : ((asMap small reset).comp (asMap small growth)).act
    (point symbols dawn 1 1 (by decide)) = point symbols dawn 2 0 (by decide) := by
  rw [← act_comp, act]
  apply Subtype.ext
  rfl

example : ((asMap small growth).comp (asMap small reset)).act
    (point symbols dawn 1 1 (by decide)) = point symbols dawn 2 2 (by decide) := by
  rw [← act_comp, act]
  apply Subtype.ext
  rfl

example (s : Change symbols) : s.Valid (fun _ => 0) dusk :=
  fun _ _ hv => False.elim (Nat.not_lt_zero _ hv)

end SquareKit.FiniteTheory.AdmissionClients
