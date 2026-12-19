import Applications.Progress.DeferredFold

/-! Transport both suspended registers and delivered answers along one
letter square. The loaded letter and the physical clock are unchanged. -/
namespace DeferredFold
open Machine PartialLoop

variable {A S T : Type} (f : S → T) (u : S → A → S) (v : T → A → T)

def project : Machine A S → Machine A T
  | ready xs s => ready xs (f s)
  | loaded x xs s => loaded x xs (f s)

def resume (step : S → A → S) (t : Machine A S) (ns : List Nat) :=
  ns.foldl (fun z n => run (split step) n z) (.inr t)

theorem transport (square : ∀ s x, f (u s x) = v (f s) x)
    (t : Machine A S) (ns : List Nat) :
    Sum.map f (project f) (resume u t ns) = resume v (project f t) ns := by
  rw [resume,resume,cuts,cuts]
  have one : Function.Semiconj (Sum.map f (project f))
      (run (split u) 1) (run (split v) 1) := by
    rintro (s|m)
    · rfl
    cases m with
    | ready xs s => cases xs <;> rfl
    | loaded x xs s =>
      change Sum.inr (ready xs (f (u s x))) = Sum.inr (ready xs (v (f s) x))
      rw [square]
  simpa only [run,Function.iterate_one,Sum.map_inr] using one.iterate_right ns.sum (.inr t)

end DeferredFold
