import Applications.FRP.Trace

/-! A finite startup delay in the processing schedule. Event times and packet
streams stay fixed, as do the times when packets are available. -/
namespace FRPSpec.Frontier.Trace
variable {T α : Type} [LinearOrder T]

def idle (k : Nat) (a : Schedule) : Schedule :=
  fun n => if n < k then none else a (n-k)

theorem count_idle (k : Nat) (a : Schedule) (source : Source) (n : Nat) :
    count (idle k a) source n = count a source (n-k) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, ih]
    by_cases h : n < k
    · simp [idle, h, Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h]
    · rw [show n+1-k = n-k+1 by omega, count]
      simp [idle, h]

theorem run_idle (s : Inputs T α) (ms : Streams T α) (k : Nat) (a : Schedule) (n : Nat) :
    run s ms (idle k a) n = run s ms a (n-k) :=
  run_eq s ms _ _ _ _ fun source => count_idle k a source n

variable {a : Schedule}

def Delivery.idleStart (d : Delivery a) (k : Nat) : Delivery (idle k a) where
  available := d.available
  monotone := d.monotone
  legal n source h := by
    unfold idle at h
    split at h
    · contradiction
    rw [count_idle]
    exact (d.legal _ _ h).trans_le (d.monotone _ (Nat.sub_le _ _))

theorem Delivery.Fair.idleStart {d : Delivery a} (h : d.Fair) (k : Nat) :
    (d.idleStart k).Fair := by
  intro source n l hl
  obtain ⟨m, hm, hc⟩ := h source n l hl
  exact ⟨m+k, by omega, by simpa only [count_idle, Nat.add_sub_cancel]⟩

/-- Even without fairness, every particular positive first delivery moves
by exactly k processing steps. An answer already present at zero stays there. -/
theorem first_idle {s : Inputs T α} {ms : Streams T α} {n : Nat} {t : T} {out : List α}
    (ready : observe (run s ms a (n+1)) t = some out)
    (pending : observe (run s ms a n) t = none) (k m : Nat) :
    observe (run s ms (idle k a) m) t = if n+1+k ≤ m then some out else none := by
  rw [run_idle]
  split
  · exact run_persists _ _ _ (by omega : n+1 ≤ m-k) ready
  · cases h : observe (run s ms a (m-k)) t with
    | none => rfl
    | some y =>
      have e := run_persists _ _ _ (by omega : m-k ≤ n) h
      rw [pending] at e
      contradiction

end FRPSpec.Frontier.Trace
