import Examples.JointExecution
import Examples.BranchExecution

namespace A
open PartialLoop SelectedFixedPoint

abbrev Registers := Nat × Nat
def fixed (rate : Nat) : Nat → Nat := fun _ => rate
def scaled (rate : Nat) : Nat → Nat := fun n => rate + n

def meter (permit : Bool) (inc : Nat → Nat) : Body Registers Nat Registers :=
  .branch (fun s => if permit then .inl s else .inr s)
    (.branch (fun (n,c) => match n with
      | 0 => Sum.inl c
      | k+1 => Sum.inr (k,c + inc (k+1)))
      (.done id) (.jump id))
    (.jump id)

theorem delivery (p : Bool) (inc : Nat → Nat) (s : Registers) (y : Nat) :
    (∃ n, run (meter p inc) n (.inr s) = .inl y) ↔
      y ∈ solution (operator (denote (meter p inc))) s :=
  (adequate _ _ _).symm

def total (inc : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => inc (k+1) + total inc k

theorem enabled (inc : Nat → Nat) (k c : Nat) :
    run (meter true inc) (k+1) (.inr (k,c)) = .inl (c + total inc k) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [tick]
    change run (meter true inc) (k+1) (.inr (k,c + inc (k+1))) = _
    rw [ih, Nat.add_assoc]
    rfl

theorem disabled (inc : Nat → Nat) (n : Nat) (s : Registers) :
    run (meter false inc) n (.inr s) = .inr s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tick]; exact ih

/-- With initial charge 5 and rate 3 the two calls cost 6 or 9. -/
theorem different :
    run (meter true (fixed 3)) 3 (.inr (2,5)) ≠
    run (meter true (scaled 3)) 3 (.inr (2,5)) := by
  rw [enabled, enabled]
  decide

example : 11 ∈ solution (operator (denote (meter true (fixed 3)))) (2,5) :=
  (delivery _ _ _ _).mp ⟨3, enabled (fixed 3) 2 5⟩

example : 14 ∈ solution (operator (denote (meter true (scaled 3)))) (2,5) :=
  (delivery _ _ _ _).mp ⟨3, enabled (scaled 3) 2 5⟩

example : run (meter false (fixed 3)) 7 (.inr (2,5)) = .inr (2,5) :=
  disabled _ _ _

example : run (meter false (scaled 3)) 7 (.inr (2,5)) = .inr (2,5) :=
  disabled _ _ _

/-- Thread the counter through tests, charging only jumps. -/
def audit {S I : Type} : Body S Nat I → Body (S × Nat) Nat (I × Nat)
  | .done f => .done fun x => f x.1
  | .jump g => .jump fun x => (g x.1,x.2+1)
  | .branch t l r =>
    .branch (fun (x,a) => Sum.map (fun y => (y,a)) (fun z => (z,a)) (t x))
      (audit l) (audit r)

theorem erase {S I : Type} (b : Body S Nat I) (x : I) (a : Nat) :
    denote b x = Sum.map id Prod.fst (denote (audit b) (x,a)) := by
  induction b with
  | done | jump => rfl
  | branch t l r hl hr =>
    simp only [audit, denote]
    cases t x
    · apply hl
    · apply hr

theorem projected (p : Bool) (inc : Nat → Nat) (ns : List Nat) (s : Registers × Nat) :
    ns.foldl (fun x n => run (meter p inc) n x) (.inr s.1) =
      Sum.map id Prod.fst (run (audit (meter p inc)) ns.sum (.inr s)) := by
  rw [cuts]
  exact transport _ _ Prod.fst (fun x => erase _ x.1 x.2) ns.sum s

example : [1,0,2].foldl (fun x n => run (meter true (fixed 3)) n x)
    (.inr (2,5)) = .inl 11 := by
  rw [projected true (fixed 3) [1,0,2] ((2,5),4)]
  rfl

example : [1,0,2].foldl (fun x n => run (meter true (scaled 3)) n x)
    (.inr (2,5)) = .inl 14 := by
  rw [projected true (scaled 3) [1,0,2] ((2,5),4)]
  rfl

example : run (audit (meter false (scaled 3))) 7 (.inr ((0,5),4)) =
    .inr ((0,5),11) := rfl

example : run (audit (meter true (fixed 3))) 2 (.inr ((2,5),4)) =
    .inr ((0,11),6) := rfl

end A
