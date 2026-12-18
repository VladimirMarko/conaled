import Examples.InterruptibleFIFO

/-! Prepay any prefix of a signed sum. A worker can have several logical
residuals with different schedules even when its final answer is fixed. -/
namespace Examples.RelationalSum
open PartialLoop RelRefinement InterruptibleFIFO JointExecution

abbrev total := program (earn (fun _ => none))

/-- Prepay exactly the jobs in xs, in their original order. -/
def Prepaid (t s : Raw) (p : Nat) : Prop :=
  ∃ xs : List Int, t.1 = xs ++ s.1 ∧ s.2 = t.2 + xs.sum ∧ p = xs.length

theorem prepay (xs ys : List Int) (c : Int) :
    Prepaid (xs ++ ys,c) (ys,c + xs.sum) xs.length :=
  ⟨xs,rfl,rfl,rfl⟩

theorem credit_steps : RelRefinement total total Prepaid 1 := by
  apply RelRefinement.of_step
  rintro ⟨ts,c⟩ ⟨ss,d⟩ p ⟨xs,h,e,rfl⟩
  dsimp only at h e
  subst ts d
  cases xs with
  | nil =>
    refine ⟨1, le_rfl, ?_⟩
    simp only [List.nil_append, List.sum_nil, add_zero, tick total 0]
    cases ss with
    | nil => exact Eq.refl c
    | cons x ys => exact ⟨0, ⟨[],rfl, (add_zero _).symm,rfl⟩, by decide⟩
  | cons x xs =>
    refine ⟨0, by decide, xs.length, ⟨xs,rfl,?_,rfl⟩, by simp [Nat.add_comm]⟩
    change c + (x :: xs).sum = c + x + xs.sum
    rw [List.sum_cons, add_assoc]

abbrev Timed := Via (BoundedRefinement.Graph Prod.snd relayDebt) Prepaid 2

theorem worker : RelRefinement (joint total) total Timed 2 :=
  (BoundedRefinement.graph_iff.mp (relay total)).comp credit_steps

theorem worker_start {t s : Raw} {p : Nat} (h : Prepaid t s p) :
    Timed (true,t) s (2*p) :=
  ⟨t,0,p,⟨rfl,rfl⟩,h,(Nat.zero_add _).symm⟩

/-- A second prepayment can split the same prefix in different places. -/
theorem split_credit (xs ys zs : List Int) (c : Int) :
    Via Prepaid Prepaid 1 (xs ++ (ys ++ zs),c) (zs,c + xs.sum + ys.sum)
      (xs.length + ys.length) :=
  ⟨_,_,_,prepay xs (ys ++ zs) c, prepay ys zs (c + xs.sum), by simp⟩

theorem split_sessions (xs ys zs : List Int) (c : Int) (ns : List Nat) :
    ∃ ms js,
      History total total Prepaid 1 (xs ++ (ys ++ zs),c) (ys ++ zs,c + xs.sum)
        xs.length ns ms ∧
      History total total Prepaid 1 (ys ++ zs,c + xs.sum) (zs,c + xs.sum + ys.sum)
        ys.length ms js ∧
      History total total (Via Prepaid Prepaid 1) 1 (xs ++ (ys ++ zs),c)
        (zs,c + xs.sum + ys.sum) (xs.length + ys.length) ns js := by
  obtain ⟨ms,h⟩ := credit_steps.sessions (prepay xs (ys ++ zs) c) ns
  obtain ⟨js,g⟩ := credit_steps.sessions (prepay ys zs (c + xs.sum)) ms
  exact ⟨ms,js,h,g,by simpa using h.comp g⟩

theorem split_bound (xs ys zs : List Int) (c : Int) (ns : List Nat) :
    ∃ js, History total total (Via Prepaid Prepaid 1) 1 (xs ++ (ys ++ zs),c)
      (zs,c + xs.sum + ys.sum) (xs.length + ys.length) ns js ∧
      js.sum ≤ ns.sum ∧ Matches (Via Prepaid Prepaid 1) 1
      (xs.length + ys.length) ns.sum js.sum
      (run total ns.sum (.inr (xs ++ (ys ++ zs),c)))
      (run total js.sum (.inr (zs,c + xs.sum + ys.sum))) := by
  obtain ⟨_,js,_,_,h⟩ := split_sessions xs ys zs c ns
  exact ⟨js,h,h.total⟩

def jobs : Raw := ([7,-2,4],0)
def paid : Raw := ([],9)

theorem unpaid_start : Prepaid jobs jobs 0 := ⟨[],rfl,rfl,rfl⟩
theorem paid_start : Prepaid jobs paid 3 := ⟨[7,-2,4],rfl,rfl,rfl⟩

theorem both (ns : List Nat) :
    (∃ ms, History (joint total) total Timed 2 (true,jobs) jobs 0 ns ms) ∧
    (∃ js, History (joint total) total Timed 2 (true,jobs) paid 6 ns js) :=
  ⟨worker.sessions (worker_start unpaid_start) ns,
    worker.sessions (worker_start paid_start) ns⟩

theorem no_decoder :
    ¬ ∃ f : Raw → Raw, ∀ t s p, Prepaid t s p → f t = s := by
  rintro ⟨f,h⟩
  have e := (h _ _ _ unpaid_start).symm.trans (h _ _ _ paid_start)
  exact (by decide : jobs ≠ paid) e

theorem no_shared_tick :
    ¬ ∃ m ≤ 1,
      Matches Prepaid 1 0 1 m (run total 1 (.inr jobs)) (run total m (.inr jobs)) ∧
      Matches Prepaid 1 3 1 m (run total 1 (.inr jobs)) (run total m (.inr paid)) := by
  rintro ⟨m,hm,h,g⟩
  cases m with
  | zero =>
    change ∃ q, Prepaid ([-2,4],7) jobs q ∧ 1 + q ≤ 0 + 1*0 at h
    obtain ⟨q,_,cost⟩ := h
    omega
  | succ n =>
    have : n = 0 := by omega
    subst n
    exact g

/-- The same relay residual at tick one is related to both logical states. -/
example : run (joint total) 1 (.inr (true,jobs)) = .inr (false,[-2,4],7) ∧
    Timed (false,[-2,4],7) ([-2,4],7) 1 ∧ Timed (false,[-2,4],7) paid 5 :=
  ⟨rfl, ⟨_,1,0,⟨rfl,rfl⟩,⟨[],rfl,rfl,rfl⟩,rfl⟩,
    ⟨_,1,2,⟨rfl,rfl⟩,⟨[-2,4],rfl,rfl,rfl⟩,rfl⟩⟩

example : run (joint total) 8 (.inr (true,jobs)) = .inl 9 :=
  worker.deadline (worker_start paid_start) (by decide) 1 9 rfl

example : run (joint total) 8 (.inr (true,jobs)) = .inl 9 :=
  worker.deadline (worker_start unpaid_start) (by decide) 4 9 rfl

example (ns : List Nat) :
    (∃ ms js, History total total Prepaid 1 jobs ([-2,4],7) 1 ns ms ∧
      History total total Prepaid 1 ([-2,4],7) paid 2 ms js ∧
      History total total (Via Prepaid Prepaid 1) 1 jobs paid 3 ns js) ∧
    (∃ ms js, History total total Prepaid 1 jobs ([4],5) 2 ns ms ∧
      History total total Prepaid 1 ([4],5) paid 1 ms js ∧
      History total total (Via Prepaid Prepaid 1) 1 jobs paid 3 ns js) :=
  ⟨split_sessions [7] [-2,4] [] 0 ns, split_sessions [7,-2] [4] [] 0 ns⟩

example (x : Int) :
    x ∈ SelectedFixedPoint.solution (operator (denote total)) jobs ↔
    x ∈ SelectedFixedPoint.solution (operator (denote total)) paid :=
  (credit_steps.comp credit_steps).selected (split_credit [7] [-2,4] [] 0) (by decide) x

end Examples.RelationalSum
