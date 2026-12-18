import Applications.Progress.SequenceTotal
import SquareKit.PartialSpine.Flatten

namespace Progress.Sequence
open SquareKit PartialSpine Order
universe u
variable {S T A B : Type u}

/-- To bound an observation after a continuous operation it suffices
to bound that operation at every finite stage. -/
theorem lift_bound (p : Step S A) (s : S) (f : Observations A → Observations B)
    (hc : ScottContinuous f) (y : Observations B)
    (h : ∀ n, f (Ideal.principal (observe p n s)) ≤ y) :
    f (meaning p s) ≤ y := by
  have mono := IdealCompletion.principal_monotone.comp (observe_mono p s)
  apply (hc (Set.range_nonempty _) mono.directed_le.directedOn_range (meaning_lub p s)).2
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  exact h n

theorem meaning_step (p : Step S A) (s : S) :
    meaning p s = match p s with
      | .inl none => Ideal.principal .nil
      | .inl (some (a,t)) => Observations.cons a (meaning p t)
      | .inr t => meaning p t := by
  apply le_antisymm
  · apply (meaning_lub p s).2
    rintro _ ⟨_|n,rfl⟩
    · exact bot_le
    simp only [observe]
    rcases p s with (_|⟨a,t⟩)|t
    · exact le_rfl
    · rw [← Observations.cons_principal]
      exact Observations.cons_monotone _ ((meaning_lub p t).1 ⟨n,rfl⟩)
    · exact (meaning_lub p t).1 ⟨n,rfl⟩
  · generalize h : p s = x
    rcases x with (_|⟨a,t⟩)|t
    · exact (meaning_lub p s).1 ⟨1,by simp only [observe,h]⟩
    · apply lift_bound p t _ (Observations.cons_continuous a)
      intro n
      exact (meaning_lub p s).1 ⟨n+1,by simp only [observe,h,Observations.cons_principal]⟩
    · apply (meaning_lub p t).2
      rintro _ ⟨n,rfl⟩
      exact (meaning_lub p s).1 ⟨n+1,by simp only [observe,h]⟩

namespace Nested

variable (p : Step S A) (q : Step T B) (init : A → T)

/-- Each outer yield installs private inner state. Discovering inner
completion costs one silent transition and resumes the saved outer state. -/
def step : Step (S × Option T) B
  | (s,none) => match p s with
    | .inl none => .inl none
    | .inr s' => .inr (s',none)
    | .inl (some (a,s')) => .inr (s',some (init a))
  | (s,some t) => match q t with
    | .inl none => .inr (s,none)
    | .inr t' => .inr (s,some t')
    | .inl (some (b,t')) => .inl (some (b,(s,some t')))

noncomputable def spec (s : S) : Observations B :=
  Observations.flatMap (meaning q ∘ init) (meaning p s)

noncomputable def pending : S × Option T → Observations B
  | (s,none) => spec p q init s
  | (s,some t) => Observations.append (meaning q t) (spec p q init s)

theorem upper (z : S × Option T) :
    meaning (step p q init) z ≤ pending p q init z := by
  apply (meaning_lub _ _).2
  rintro _ ⟨n,rfl⟩
  induction n generalizing z with
  | zero => exact bot_le
  | succ n ih =>
    rcases z with ⟨s,_|t⟩
    · simp only [observe, step, pending, spec, meaning_step p s]
      rcases p s with (_|⟨a,s'⟩)|s'
      · simp [Observations.flatMap]
      · rw [Observations.flatMap_cons]
        exact ih (s',some (init a))
      · exact ih (s',none)
    · simp only [observe, step, pending, meaning_step q t]
      rcases q t with (_|⟨b,t'⟩)|t'
      · rw [Observations.append_nil]
        exact ih (s,none)
      · rw [← Observations.cons_principal, Observations.append_cons]
        exact Observations.cons_monotone b (ih (s,some t'))
      · exact ih (s,some t')

/-- While the outer state is suspended, any justified suffix can follow
a completed inner computation. Infinite and unknown ends hide it. -/
theorem resume (s : S) (t : T) {ys : Observations B}
    (h : ys ≤ meaning (step p q init) (s,none)) :
    Observations.append (meaning q t) ys ≤ meaning (step p q init) (s,some t) := by
  apply lift_bound q t _ (Observations.append_left_continuous ys)
  intro n
  induction n generalizing t with
  | zero => exact (Observations.append_bottom ys).le.trans bot_le
  | succ n ih =>
    rw [meaning_step (step p q init)]
    simp only [step, observe]
    rcases q t with (_|⟨b,t'⟩)|t'
    · exact (Observations.append_nil ys).le.trans h
    · rw [← Observations.cons_principal, Observations.append_cons]
      exact Observations.cons_monotone b (ih t')
    · exact ih t'

theorem square (s : S) : meaning (step p q init) (s,none) = spec p q init s := by
  refine le_antisymm (upper p q init (s,none)) ?_
  apply lift_bound p s _ (Observations.flatMap_continuous _)
  intro n
  induction n generalizing s with
  | zero => simp [observe, Observations.flatMap]
  | succ n ih =>
    rw [meaning_step (step p q init)]
    simp only [step, observe]
    rcases p s with (_|⟨a,s'⟩)|s'
    · simp [Observations.flatMap]
    · rw [← Observations.cons_principal, Observations.flatMap_cons]
      exact resume p q init s' (init a) (ih s')
    · exact ih s'

theorem residual (z : S × Option T) :
    meaning (step p q init) z = pending p q init z := by
  rcases z with ⟨s,_|t⟩
  · exact square p q init s
  · exact le_antisymm (upper p q init _) (resume p q init s t (square p q init s).ge)

end Nested

/-- Output accumulation is external to the machine state. A dead cursor
costs no further pulls. -/
def collect (p : Step S A) : List A × Option S → List A × Option S
  | (xs,none) => (xs,none)
  | (xs,some s) => match p s with
    | .inl none => (xs,none)
    | .inr t => (xs,some t)
    | .inl (some (a,t)) => (xs ++ [a],some t)

def session (p : Step S A) (s : S) (ns : List Nat) :=
  ns.foldl (fun z n => (collect p)^[n] z) ([],some s)

theorem history (p : Step S A) (s : S) (ns : List Nat) :
    session p s ns = (collect p)^[ns.sum] ([],some s) := by
  induction ns using List.reverseRecOn with
  | nil => rfl
  | append_singleton ns n ih =>
    unfold session at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.sum_append,
      List.sum_singleton, Nat.add_comm, Function.iterate_add_apply]

theorem Simulates.session_eq {p : Step S A} {q : Step T A} {f : S → T}
    (h : Simulates p q f) (s : S) (ns : List Nat) :
    session q (f s) ns = Prod.map id (Option.map f) (session p s ns) := by
  have e : Function.Semiconj (Prod.map (id : List A → List A) (Option.map f))
      (collect p) (collect q) := by
    rintro ⟨xs,_|t⟩
    · rfl
    simp only [collect, Prod.map, Option.map, h t]
    rcases p t with (_|⟨a,z⟩)|z <;> rfl
  rw [history, history]
  exact (e.iterate_right ns.sum ([],some s)).symm

end Progress.Sequence
