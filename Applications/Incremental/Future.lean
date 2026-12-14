import Applications.Incremental.Stateful

/-! The information determined by every finite continuation.
Model a rejected request by transitioning to a state reporting the error.
Attempts, including attempts after rejection, always have a transition. -/
namespace Incremental.Future

variable {S E O K T : Type}

/-- Information order on summaries, ignoring unreachable codes. -/
def Refines (a : S → K) (b : S → T) : Prop :=
  ∀ ⦃s t⦄, a s = a t → b s = b t

/-- One-step condition for a summary to support both reading and further edits. -/
structure Stable (step : S → E → S) (see : S → O) (key : S → K) : Prop where
  read : Refines key see
  next : ∀ e, Refines key (fun s => key (step s e))

def answers (step : S → E → S) (see : S → O) (s : S) (es : List E) : O :=
  see (es.foldl step s)

variable {step : S → E → S} {see : S → O} {key : S → K}

/-- The image of this function realizes the behavioral quotient. Reading
uses the empty list and advancing precomposes with cons. -/
theorem stable_answers (step : S → E → S) (see : S → O) :
    Stable step see (answers step see) where
  read _ _ h := congrFun h []
  next e _ _ h := funext fun es => congrFun h (e :: es)

theorem Stable.least (h : Stable step see key) : Refines key (answers step see) := by
  intro s t eq
  funext es
  induction es generalizing s t with
  | nil => exact h.read eq
  | cons e es ih => exact ih (h.next e eq)

/-- A downstream summary may hide intermediate observations. Its step
must still agree with the one induced by upstream edits. -/
theorem Stable.pullback {advance : K → E → K} {out : K → O} {save : K → T}
    (h : Stable advance out save)
    (commutes : ∀ s e, key (step s e) = advance (key s) e) :
    Stable step (out ∘ key) (save ∘ key) where
  read _ _ eq := h.read eq
  next e s t eq := by
    simp only [Function.comp_apply, commutes]
    exact h.next e eq

/-- Even a history-dependent implementation with many valid states for
one input cannot use the same state for two distinguishable inputs. -/
theorem shared_state {A B : ChangeObj} {f : A.X → B.X} {r : Stateful.Ops A B}
    {Valid : A.X → r.State → Prop} (laws : Stateful.Laws f r Valid)
    {x y : A.X} {s : r.State} (hx : Valid x s) (hy : Valid y s) :
    answers A.update f x = answers A.update f y := by
  funext es
  induction es generalizing x y s with
  | nil => exact (laws.observe x s hx).symm.trans (laws.observe y s hy)
  | cons e es ih => exact ih (laws.repair x s e hx) (laws.repair y s e hy)

end Incremental.Future
