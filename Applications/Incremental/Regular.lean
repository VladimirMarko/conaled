import Applications.Incremental.Pass
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Sequential changes and the observation available from a stateful implementation. -/
namespace Incremental

variable {A B C : ChangeObj}

/-- Two adjacent edits may be grouped. The second increment sees the edited input. -/
structure Map.Regular [Zero A.Delta] [Add A.Delta] [Zero B.Delta] [Add B.Delta]
    (f : Map A B) : Prop where
  zero : ∀ x, f.change x 0 = 0
  add : ∀ x u v, f.change x (u + v) = f.change x u + f.change (A.update x u) v

theorem Map.Regular.comp [Zero A.Delta] [Add A.Delta] [Zero B.Delta] [Add B.Delta]
    [Zero C.Delta] [Add C.Delta] {f : Map A B} {g : Map B C}
    (hg : g.Regular) (hf : f.Regular) : (Incremental.comp g f).Regular where
  zero x := by change g.change _ (f.change x 0) = _; rw [hf.zero, hg.zero]
  add x u v := by
    change g.change _ (f.change x (u + v)) = _ + _
    rw [hf.add, hg.add, f.correct]
    rfl

/-- Unique output increments force regularity when both updates respect batching. -/
theorem Map.regular_of_injective [Zero A.Delta] [Add A.Delta] [Zero B.Delta] [Add B.Delta]
    (f : Map A B) (az : ∀ x, A.update x 0 = x) (bz : ∀ y, B.update y 0 = y)
    (aa : ∀ x u v, A.update x (u + v) = A.update (A.update x u) v)
    (ba : ∀ y u v, B.update y (u + v) = B.update (B.update y u) v)
    (inj : ∀ y, Function.Injective (B.update y)) : f.Regular where
  zero x := inj (f.run x) (by rw [f.correct, az, bz])
  add x u v := inj (f.run x) (by rw [f.correct, aa, ba, f.correct, f.correct])

/-- Accumulate the actual emissions, keeping the post-edit state for the next step. -/
def Stateful.Ops.emissions [AddMonoid B.Delta] (r : Stateful.Ops A B)
    (s : r.State) : List A.Delta → B.Delta
  | [] => 0
  | u :: us => (r.repair s u).2 + r.emissions (r.repair s u).1 us

/-- Replay alone compares observations. With cancellable output updates each step
emits the specified change, so regularity also determines the accumulated emission. -/
theorem Map.Regular.emissions [AddMonoid A.Delta] [AddMonoid B.Delta]
    {f : Map A B} (hf : f.Regular) (inj : ∀ y, Function.Injective (B.update y))
    {r : Stateful.Ops A B} {P : A.X → r.State → Prop} (h : Stateful.Laws f.run r P)
    (x : A.X) (s : r.State) (hs : P x s) (ds : List A.Delta) :
    r.emissions s ds = f.change x ds.sum := by
  induction ds generalizing x s with
  | nil => exact (hf.zero x).symm
  | cons u us ih =>
    have hv := h.repair x s u hs
    have step : (r.repair s u).2 = f.change x u := by
      apply inj (r.observe s)
      rw [h.boundary _ _ _ hs, h.observe _ _ hv, h.observe _ _ hs, f.correct]
    rw [Stateful.Ops.emissions, List.sum_cons, hf.add, step, ih _ _ hv]

end Incremental
