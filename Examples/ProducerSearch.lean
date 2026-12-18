import SquareKit.PartialLoop
import Examples.Nested

namespace Examples.ProducerSearch
open SquareKit PartialSpine Progress.Sequence PartialLoop SelectedFixedPoint
variable {S T A : Type}

/-- Outer none means insufficient information. Inner none witnesses the end. -/
def first (test : A → Bool) : PartialSpine A → Option (Option A)
  | .bottom => none
  | .nil => some none
  | .cons a xs => if test a then some (some a) else first test xs

theorem stable (test : A → Bool) {x y : PartialSpine A} {r : Option A}
    (h : x ≤ y) (e : first test x = some r) : first test y = some r := by
  induction h with
  | bottom => cases e
  | nil => exact e
  | cons a _ ih =>
    cases ha : test a <;> simp [first, ha] at e ⊢
    · exact ih e
    · exact e

def body (p : Step S A) (test : A → Bool) : Body S (Option A) S :=
  .branch p
    (.branch (fun x => match x with
      | none => Sum.inl ()
      | some pair => Sum.inr pair)
      (.done fun _ => none)
      (.branch (fun (a,t) => if test a then Sum.inl a else Sum.inr t)
        (.done some) (.jump id)))
    (.jump id)

theorem decision (p : Step S A) (test : A → Bool) (s : S) :
    denote (body p test) s = match p s with
      | .inl none => .inl none
      | .inl (some (a,t)) => if test a then .inl (some a) else .inr t
      | .inr t => .inr t := by
  unfold body
  rw [denote]
  rcases p s with (_|⟨a,t⟩)|t
  · rfl
  · cases h : test a <;> simp [Sum.elim, denote, h]
  · rfl

theorem ordered (p : Step S A) (test : A → Bool) (r : Option A) (n : Nat) (s : S) :
    run (body p test) n (.inr s) = .inl r ↔
      first test (Progress.Sequence.observe p n s) = some r := by
  induction n generalizing s with
  | zero => simp [run, Progress.Sequence.observe, first]
  | succ n ih =>
    rw [tick, decision, Progress.Sequence.observe]
    rcases p s with (_|⟨a,t⟩)|t
    · simp [first]
    · cases h : test a <;> simp [first, h, ih]
    · exact ih t

/-- The ideal alone determines all results even when finite timings differ. -/
theorem selected (p : Step S A) (test : A → Bool) (r : Option A) (s : S) :
    r ∈ solution (operator (denote (body p test))) s ↔
      ∃ x ∈ meaning p s, first test x = some r := by
  rw [adequate]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨_,⟨n,le_rfl⟩,(ordered _ _ _ _ _).mp h⟩
  · rintro ⟨x,⟨n,h⟩,e⟩
    exact ⟨n,(ordered _ _ _ _ _).mpr (stable test h e)⟩

theorem sessions {p : Step S A} {q : Step T A} {f : S → T}
    (h : Simulates p q f) (test : A → Bool) (ns : List Nat) (s : S) :
    ns.foldl (fun z n => run (body q test) n z) (.inr (f s)) =
      Sum.map id f (run (body p test) ns.sum (.inr s)) := by
  rw [cuts]
  apply transport
  intro x
  rw [decision, decision, h x]
  rcases p x with (_|⟨a,t⟩)|t
  · rfl
  · cases e : test a <;> simp [e]
  · rfl

open NestedRows in
theorem rows_search (len value : Expr) (test : Nat → Bool) (ns : List Nat)
    (s : List Nat × Option (Bool × Nat × Nat)) :
    ns.foldl (fun z n => run (body (emit len value) test) n z) (.inr (encode s)) =
      Sum.map id encode (run (body (rows (NestedRows.denote len) (NestedRows.denote value))
        test) ns.sum (.inr s)) :=
  sessions (simulation len value) test ns s

def misses : Step Nat Nat := fun i => .inl (some (0,i+1))
def silent : Step Nat Nat := fun i => .inr (i+1)
def delayed : Step Nat Nat
  | 0 => .inr 1
  | 1 => .inl (some (0,2))
  | _ => .inl (some (1,3))

theorem pending (n i : Nat) :
    run (body misses (· == 1)) n (.inr i) = .inr (i+n) ∧
    run (body silent (· == 1)) n (.inr i) = .inr (i+n) := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [tick, tick, show i + n.succ = i + 1 + n by omega]
    exact ih (i+1)

example : run (body delayed (· == 1)) 1 (.inr 2) = .inl (some 1) := rfl
example : run (body delayed (· == 1)) 1 (.inr 0) = .inr 1 := rfl
example : [1,0,1,1].foldl (fun z n => run (body delayed (· == 1)) n z) (.inr 0) =
    .inl (some 1) := rfl
example : run (body NestedRows.outer (· == 1)) 2 (.inr [0]) = .inl none := rfl

theorem first_partition (p : Step S A) (test : A → Bool) (left : S → Bool)
    (s : S) (r : Option A) :
    r ∈ solution (inner (splitCalls (denote (body p test)) left)) s ↔
      ∃ x ∈ meaning p s, first test x = some r := by
  rw [partitioned, selected]

theorem endless (r : Option Nat) (i : Nat) :
    r ∉ solution (operator (denote (body misses (· == 1)))) i ∧
    r ∉ solution (operator (denote (body silent (· == 1)))) i := by
  simp only [adequate]
  constructor
  · rintro ⟨n,h⟩
    rw [(pending n i).1] at h
    cases h
  · rintro ⟨n,h⟩
    rw [(pending n i).2] at h
    cases h

open NestedRows in
example :
    meaning (emit arg inc) (.wait [] 1 3) = meaning (emit arg inc) (.send [] 1 3) ∧
    run (body (emit arg inc) (· == 3)) 1 (.inr (.wait [] 1 3)) = .inr (.send [] 1 3) ∧
    run (body (emit arg inc) (· == 3)) 1 (.inr (.send [] 1 3)) = .inl (some 3) :=
  ⟨silence rfl,rfl,rfl⟩

end Examples.ProducerSearch
