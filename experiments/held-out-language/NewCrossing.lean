import Sampling

/-! Add new crossing operations without changing either materializer. -/
namespace Weaving.NewCrossing
open FirstOrderCompiler FirstOrderCompiler.Display Sampling
open StackMachine.PeriodicRows

inductive Mark where
  | invertSquare
  | highlightTwo

def applyMark : Mark → Nat → Nat
  | .invertSquare => fun n => n*n + 1
  | .highlightTwo => fun n => if n = 2 then 1 else 0

abbrev op := @interpret Mark applyMark
variable {Γ : Ctx} {G : Display Op Γ}

def crossingAt (u : Mark) (t : Count (.base :: .base :: Γ)) :
    Cell (Extended Mark) Γ .base :=
  .prim (.old .parity) (.prim (.user u) (embed t))

theorem eval_mark (u : Mark) (t : Count (.base :: .base :: Γ))
    (ρ : Val Nat (context Γ)) (i j : Nat) :
    eval op (crossingAt u t) ((ρ, i), j) =
      applyMark u (eval meaning t ((ρ, i), j)) % 2 := by
  rw [crossingAt, eval, eval, eval_embed]
  rfl

/-- Only the new operation needs a congruence proof. -/
def admit (u : Mark) (h : ∀ m n, m % 2 = n % 2 → applyMark u m % 2 = applyMark u n % 2)
    (t : Count (.base :: .base :: Γ)) : Sampler op (crossingAt u t) :=
  twoColumns applyMark (by
    intro ρ i j _
    rw [eval_mark, eval_mark]
    exact h _ _ (parity t ρ i j))

def invert (t : Count (.base :: .base :: Γ)) : Sampler op (crossingAt .invertSquare t) :=
  admit .invertSquare (by
    intro m n h
    change (m*m+1) % 2 = (n*n+1) % 2
    rw [Nat.add_mod (m*m), Nat.add_mod (n*n), Nat.mul_mod m, Nat.mul_mod n, h]) t

def changed (w : Wedge G) (x : Point meaning G) :=
  materialize (embed w.height) (embed width) (some (invert w.body)) x.val

theorem changed_eq (w : Wedge G) (x : Point meaning G) :
    (changed w x).1.expand = Array.ofFn fun i : Fin (eval meaning w.height x.val) =>
      Array.ofFn fun j : Fin (i.val+1) =>
        some (applyMark .invertSquare (eval meaning w.body ((x.val, i.val), j.val)) % 2) := by
  rw [changed, expand_eq _ _ _ _ (triangular applyMark), eval_embed]
  congr 1
  funext i
  congr 1
  funext j
  rw [eval_mark]

def spike : Cell (Extended Mark) [.base] .base := crossingAt .highlightTwo (.var .here)

theorem spike_eq (x i j : Nat) :
    eval op spike ((((),x),i),j) = if j = 2 then 1 else 0 := by
  change (if j = 2 then 1 else 0) % 2 = _
  split <;> rfl

theorem no_period (d : Nat) : ¬ Periodic op spike d := by
  intro h
  by_cases short : d+1 ≤ 2
  · have e := h ((),3) 2 2 (by decide)
    have k : 2 % (d+1) < d+1 := Nat.mod_lt _ (by omega)
    rw [spike_eq, spike_eq, ite_eq_right (by omega), ite_eq_left rfl] at e
    contradiction
  · have e := h ((),d+4) (2+(d+1)) (2+(d+1)) (by omega)
    rw [spike_eq, spike_eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      ite_eq_left rfl, ite_eq_right (by omega)] at e
    contradiction

def ordinary (k : Nat) :=
  materialize (op := op) (cell := spike) (.var .here) (embed width) none ((), k)

theorem fallback_read (k i j : Nat) :
    (ordinary k).1.read i j =
      if j < i+1 then
        if i < k then (some (if j = 2 then 1 else 0), 3) else (none, 2)
      else (none, 1) := by
  rw [ordinary, read_eq _ _ _ _ (triangular applyMark), spike_eq]
  rfl

theorem no_sampler (a : Option (Sampler op spike)) : a = none := by
  cases a with
  | none => rfl
  | some s => exact (no_period s.d s.recover).elim

theorem ordinary_eq (k : Nat) :
    (ordinary k).1.expand = Array.ofFn fun i : Fin k =>
      Array.ofFn fun j : Fin (i.val+1) => some (if j.val = 2 then 1 else 0) := by
  rw [ordinary, expand_eq _ _ _ _ (triangular applyMark)]
  congr 1
  funext i
  congr 1
  funext j
  rw [spike_eq]

/-- The same primitive in a column-independent expression admits sampling. -/
def highlightRow : Cell (Extended Mark) [.base] .base :=
  crossingAt .highlightTwo (.var (.there .here))

def rowSampler : Sampler op highlightRow := twoColumns applyMark (by
  intro ρ i j _
  rfl)

example : (ordinary 3).1.read 2 2 = (some 1, 3) ∧
    (ordinary 3).1.read 2 0 = (some 0, 3) := by decide

example : (store applyMark sample (point 0) true).1.rows = #[] := by decide
example : (store applyMark sample (point 1) true).1.rows = #[#[1]] := by decide
example : (store applyMark sample (point 2) true).1.rows = #[#[0], #[1,0]] := by decide

example :
    (store applyMark forward (point 1) true).1.read 2 1 = (some 0, 4) ∧
    (store applyMark reverse (point 1) true).1.read 2 1 = (some 1, 4) := by decide

example : (changed forward (point 1)).1.read 2 1 = (some 1, 4) ∧
    (changed reverse (point 1)).1.read 2 1 = (some 0, 4) := by decide

example :
    let selected := fun w : Wedge input =>
      (changed (w.reindex (shift.comp twice)) (point 1)).1.read 2 1
    selected ⟨.var .here, .var (.there .here)⟩ = (some 1, 4) ∧
      selected ⟨.var .here, .var .here⟩ = (some 0, 4) := by decide

/-- At height four, assembling the sample saves five dispatches. In a
workload charging dispatches and read operations equally, five reads of
the repair location consume the saving. -/
def workload (enabled : Bool) (reads : Nat) :=
  let t := store applyMark sample (point 4) enabled
  t.2 + reads * (t.1.read 2 1).2

theorem threshold (reads : Nat) : workload true reads < workload false reads ↔ reads < 5 := by
  have compact : (store applyMark sample (point 4) true).2 = 33 := by decide
  have full : (store applyMark sample (point 4) false).2 = 38 := by decide
  rw [workload, workload, compact, full, Sampling.read, Sampling.read]
  change 33 + reads * 4 < 38 + reads * 3 ↔ _
  omega

/-- Change the earlier input, leaving both local indices available.
Transport the evidence instead of proving a new operation law. -/
def doubleInput : Term.Sub (Extended Mark) [.base] [.base] :=
  Term.Sub.pair Term.Sub.terminal (.prim (.old .add) (.pair (.var .here) (.var .here)))

def twiceChanged (k : Nat) :=
  materialize (Term.subst doubleInput (embed sample.height))
    (Term.subst (Term.liftSub doubleInput) (embed width))
    (some ((invert sample.body).subst op doubleInput)) ((),k)

theorem twice_changed (k : Nat) :
    (twiceChanged k).1.expand = (changed sample (point (k+k))).1.expand := by
  have h := expand_subst (embed sample.height) (embed width)
    (some (invert sample.body)) (triangular applyMark) doubleInput ((),k)
  exact h

example : (twiceChanged 2).1.rows.size = 4 := by decide

end Weaving.NewCrossing
