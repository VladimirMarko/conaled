import Examples.CompiledCountdown
import Examples.Simultaneous

namespace Examples.JointExecution
open PartialLoop SelectedFixedPoint CertificateLoop

variable {S A I : Type}

/-- A jump from the worker enters a relay, which spends a tick handing
the registers back. The Boolean selects the next equation to run. -/
def redirect {I : Type} : Body S A I → Body (Bool × S) A I
  | .done f => .done f
  | .jump g => .jump fun x => (false,g x)
  | .branch t l r => .branch t (redirect l) (redirect r)

theorem redirect_correct (b : Body S A I) (x : I) :
    denote (redirect b) x = Sum.map id (fun s => (false,s)) (denote b x) := by
  induction b with
  | done | jump => rfl
  | branch t l r hl hr =>
    simp only [redirect, denote]
    cases t x
    · apply hl
    · apply hr

def joint (b : Body S A S) : Body (Bool × S) A (Bool × S) :=
  .branch (fun (w,s) => if w then Sum.inl s else Sum.inr s)
    (redirect b) (.jump fun s => (true,s))

theorem schedule (b : Body S A S) (s : S) (n : Nat) :
    run (joint b) (2*n) (.inr (true,s)) =
      Sum.map id (fun t => (true,t)) (run b n (.inr s)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, tick, tick b]
    change run (joint b) (2*n+1) (denote (redirect b) s) = _
    rw [redirect_correct]
    cases denote b s with
    | inl a => simp
    | inr t =>
      change run (joint b) (2*n+1) (.inr (false,t)) = _
      rw [tick]
      exact ih t

/-- Both solution coordinates can be queried. For a relay query the first
tick just transfers control. -/
theorem joint_delivery (b : Body S A S) (s : S) (a : A) (w : Bool) :
    (let z := solution (coupled (worker (operator (denote b))) relay)
     a ∈ (if w then z.1 else z.2) s) ↔
      ∃ n, run (joint b) n (.inr (w,s)) = .inl a := by
  rw [stages]
  simp only [ite_self, adequate]
  have h : (∃ n, run b n (.inr s) = .inl a) ↔
      ∃ n, run (joint b) n (.inr (true,s)) = .inl a := by
    constructor
    · rintro ⟨n,e⟩
      exact ⟨2*n,by rw [schedule,e]; rfl⟩
    · rintro ⟨n,e⟩
      have he := schedule b s n
      rw [two_mul, run, Function.iterate_add_apply] at he
      change run (joint b) n (run (joint b) n (.inr (true,s))) = _ at he
      rw [e, delivered] at he
      refine ⟨n,?_⟩
      cases hx : run b n (.inr s) <;> simp [hx] at he ⊢
      exact he.symm
  rw [h]
  cases w
  · constructor
    · rintro ⟨n,e⟩
      exact ⟨n+1,by rw [tick]; exact e⟩
    · rintro ⟨_|n,e⟩
      · cases e
      · rw [tick] at e
        exact ⟨n,e⟩
  · rfl

open CompiledCountdown in
example :
    run (body true 4) 3 (.inr (2,[])) = .inl (⟨4,by decide⟩,[2,1,0]) ∧
    run (joint (body true 4)) 3 (.inr (true,2,[])) = .inr (false,0,[1,2]) ∧
    run (joint (body true 4)) 5 (.inr (true,2,[])) = .inl (⟨4,by decide⟩,[2,1,0]) :=
  ⟨rfl,rfl,rfl⟩

/-- A finite observation of a seeded clock. -/
def advance (f : A → A) : Body (Nat × A) A (Nat × A) :=
  .branch (fun (n,x) => match n with
    | 0 => Sum.inl x
    | k+1 => Sum.inr (k,x))
    (.done id) (.jump fun (k,x) => (k,f x))

theorem advance_correct (f : A → A) (a : A) (n : Nat) :
    run (advance f) (n+1) (.inr (n,a)) = .inl (f^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [tick, Function.iterate_succ_apply]
    exact ih (f a)

open Simultaneous

theorem direct (p : A → A) (a : A) (n : Nat) :
    run (advance (Simultaneous.tick p)) (n+1) (.inr (n,a,a)) = .inl (clock p a n) := by
  rw [advance_correct]
  congr 1
  induction n with
  | zero => exact (congrFun (clock_eq p a) 0).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    exact (congrFun (clock_eq p a) (n+1)).symm

/-- After elimination, two clock ticks need one scalar iteration.
At an odd observation one extra application recovers the right register. -/
def recover (p : A → A) (odd : Bool) (x : A) :=
  (x, if odd then p x else x)

theorem eliminated (p : A → A) (a : A) (n : Nat) (odd : Bool) :
    Sum.map (recover p odd) id (run (advance p) (n+1) (.inr (n,a))) =
      .inl (clock p a (2*n + odd.toNat)) := by
  have h : clock p a (2*n) = (p^[n] a,p^[n] a) := by
    induction n with
    | zero => exact congrFun (clock_eq p a) 0
    | succ n ih =>
      have step (i : Nat) : clock p a (i+1) = Simultaneous.tick p (clock p a i) :=
        congrFun (clock_eq p a) (i+1)
      rw [Nat.mul_succ, show 2*n+2 = 2*n+1+1 by rfl, step, step, ih,
        Function.iterate_succ_apply']
      rfl
  rw [advance_correct]
  cases odd
  · rw [Bool.toNat_false, Nat.add_zero, h]; rfl
  · have step : clock p a (2*n+1) = Simultaneous.tick p (clock p a (2*n)) :=
      congrFun (clock_eq p a) (2*n+1)
    rw [Bool.toNat_true, step, h]
    rfl

/-- Either call table can be selected first on the eliminated side. -/
theorem partition_delivery (b : Body S A S) (left : S → Bool) (s : S) (a : A) :
    a ∈ solution (inner (splitCalls (denote b) left)) s ↔
      ∃ n, run (joint b) n (.inr (true,s)) = .inl a := by
  rw [partitioned, ← joint_delivery, stages]
  rfl

open CompiledCountdown in
theorem suspended_pair :
    run (joint (body true 4)) 4 (.inr (true,2,[])) = .inr (true,0,[1,2]) := by
  change run (joint (body true 4)) (2*2) (.inr (true,2,[])) = _
  rw [schedule]
  rfl

/-- Both programs deliver the same pair at index five. -/
theorem fifth (p : A → A) (a : A) :
    ∃ z, run (advance (Simultaneous.tick p)) 6 (.inr (5,a,a)) = .inl z ∧
      Sum.map (recover p true) id (run (advance p) 3 (.inr (2,a))) = .inl z :=
  ⟨clock p a 5, direct p a 5, eliminated p a 2 true⟩

end Examples.JointExecution
