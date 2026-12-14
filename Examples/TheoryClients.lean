import Examples.TheoryReplay

/-! A direct Lean client of the same finite signature as signals.theory.
This route builds typed terms without the reader. -/
namespace SquareKit.FiniteTheory.Signals
open FirstOrderCompiler

def symbols : Vocabulary :=
  [⟨"rest", .nullary⟩, ⟨"flip", .unary⟩, ⟨"tint", .unary⟩]

def lamp (on : Value 2) : Model 2 :=
  [("rest", [0]), ("flip", [on, 0, 0]), ("tint", [2, 0, 0])]

def lit : View 2 := view [0, 1, 1]

def limit (x : Value 2) : Nat := if x = 0 then 3 else 1

def toggle : Op symbols .base .base :=
  .call ⟨"flip", .unary⟩ (by decide)

def blink : Program symbols :=
  .letE (.prim toggle (.var (.there .here)))
    (.letE (.prim toggle (.var .here)) (.prim toggle (.var .here)))

def flash : Program symbols :=
  .prim (.call ⟨"tint", .unary⟩ (by decide)) (.var (.there .here))

def route : Query 2 symbols :=
  ⟨⟨"lit", "gold", ["blue"], "green"⟩, [0,1,1], lamp 1, [lamp 2], lamp 2, limit, blink⟩

theorem compatible : route.Guarantee :=
  route.guarantee (by decide +kernel)

theorem exact_fails : ¬ Preserves symbols (fun x : Value 2 => x.val) (lamp 1) (lamp 2) := by
  intro h
  have e := h blink 0 2 0 2 rfl rfl
  rw [run_eq, run_eq] at e
  exact (by decide : (1 : Nat) ≠ 2) e

theorem same_light (x v : Value 2) :
    lit (run (lamp 1) blink x v) = lit (run (lamp 1) flash x v) := by
  rw [run_eq, run_eq]
  revert x v
  decide +kernel

example : run (lamp 1) blink 0 2 = 1 ∧ run (lamp 1) flash 0 2 = 2 := by
  rw [run_eq, run_eq]
  exact ⟨rfl, rfl⟩

example : Closed limit (lamp 1) flash := by decide +kernel

example : ¬ Closed limit (lamp 1)
    (substitute blink (.var .here) (.var (.there .here))) := by
  intro h
  exact Nat.lt_irrefl 1 (h 1 0 (by decide))

end SquareKit.FiniteTheory.Signals
namespace SquareKit.FiniteTheory
variable {n : Nat} {σ : Vocabulary} {o : View n} {L R : Model n}

theorem preserves_iff_laws : Preserves σ o L R ↔ Laws σ o L R := by
  refine ⟨?_, Laws.preserves⟩
  intro h
  simp only [Preserves, run_eq] at h
  rintro ⟨name, a⟩ mem
  cases a with
  | nullary =>
    intro x y _
    cases x
    cases y
    exact h (.prim (.call ⟨name, .nullary⟩ mem) .unit) 0 0 0 0 rfl rfl
  | unary =>
    intro x y e
    exact h (.prim (.call ⟨name, .unary⟩ mem) (.var .here)) 0 x 0 y rfl e
  | binary =>
    intro x y e
    exact h (.prim (.call ⟨name, .binary⟩ mem)
      (.pair (.var (.there .here)) (.var .here))) x.1 x.2 y.1 y.2 e.1 e.2

theorem related_legal (q : Query n σ) (h : q.Guarantee)
    (x v y w : Value n) (hv : v.val < q.limit x) (hw : w.val < q.limit y)
    (hx : view q.labels x = view q.labels y) (he : view q.labels v = view q.labels w) :
    (run q.source q.term x v).val < q.limit x ∧
    (run q.target q.term y w).val < q.limit y ∧
    view q.labels (run q.source q.term x v) = view q.labels (run q.target q.term y w) :=
  ⟨(h.2 x v hv).1, (h.2 y w hw).2.1, h.1 _ x v y w hx he⟩

end SquareKit.FiniteTheory

namespace SquareKit.FiniteTheory.Signals

theorem endpoint_laws : Laws symbols lit (lamp 1) (lamp 2) :=
  preserves_iff_laws.mp compatible.1

example : (run (lamp 1) blink 1 0).val < 1 ∧ (run (lamp 2) blink 2 0).val < 1 ∧
    lit (run (lamp 1) blink 1 0) = lit (run (lamp 2) blink 2 0) :=
  related_legal route compatible 1 0 2 0 (by decide) (by decide) rfl rfl

end SquareKit.FiniteTheory.Signals
