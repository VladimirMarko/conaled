import Direct
import Named

namespace Comparison
open QueueInput PartialLoop SelectedFixedPoint

/-- A list recurrence independent of either compiler input or queue library. -/
def next (p : Policy) : Raw → Int ⊕ Raw
  | ([],a) => .inl a
  | (x::xs,a) => .inr (xs ++ (p x).toList, a+x)

def reference (p : Policy) : Nat → Raw → Int ⊕ Raw
  | 0, s => .inr s
  | n+1, s => Sum.elim Sum.inl (reference p n) (next p s)

private theorem reflects (p : Policy) (b : Body Raw Int Raw)
    (h : ∀ x, denote b x = next p x) (n : Nat) (s : Raw) :
    run b n (.inr s) = reference p n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tick, h, reference]
    cases next p s with
    | inl a => exact delivered _ _ _
    | inr t => exact ih t

/-- The queue word is observable even if two jobs have the same total. -/
example : reference special 1 ([2,5],0) = .inr ([5,3],2) := rfl

theorem forever (n : Nat) (xs : List Int) (a : Int) (h : xs ≠ []) :
    ∃ ys b, reference some n (xs,a) = .inr (ys,b) ∧ ys.length = xs.length := by
  induction n generalizing xs a with
  | zero => exact ⟨xs,a,rfl,rfl⟩
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨ys,b,e,l⟩ := ih (xs ++ [x]) (a+x) (by simp)
      exact ⟨ys,b,e,by simpa using l⟩

private theorem selected_iff (p : Policy) (b : Body Packed Int Packed)
    (s : Packed) (r : Int)
    (h : ∀ n, Sum.map id decode (run b n (.inr s)) = reference p n (decode s)) :
    r ∈ solution (operator (denote b)) s ↔
      ∃ n, reference p n (decode s) = .inl r := by
  rw [adequate]
  apply exists_congr
  intro n
  rw [← h]
  cases run b n (.inr s) <;> simp

/-- Changing implementations between cuts keeps a delivered value and
hands the exact queue and credit to the second program on suspension. -/
private theorem handoff (p : Policy) (b c : Body Packed Int Packed)
    (hb : ∀ n s, Sum.map id decode (run b n (.inr s)) = reference p n (decode s))
    (hc : ∀ n s, Sum.map id decode (run c n (.inr s)) = reference p n (decode s))
    (m n : Nat) (s : Packed) :
    Sum.map id decode (run c n (run b m (.inr s))) = reference p (m+n) (decode s) := by
  have split_run : run b (m+n) (.inr s) = run b n (run b m (.inr s)) := by
    rw [Nat.add_comm, run, run, run, Function.iterate_add_apply]
  rw [← hb, split_run]
  cases run b m (.inr s) with
  | inl r => rw [delivered, delivered]
  | inr t => rw [hb,hc]

theorem direct (p : Policy) (n : Nat) (s : Packed) :
    Sum.map id decode (run (Direct.packed p) n (.inr s)) = reference p n (decode s) := by
  rw [← transport _ _ _ (Direct.square p)]
  apply reflects
  rintro ⟨_|⟨x,xs⟩,a⟩
  · rfl
  · cases e : p x <;> simp [denote, Direct.plain, Direct.plainStep, next, e]

theorem named (p : Policy) (n : Nat) (s : Packed) :
    Sum.map id decode (run (Named.packed p) n (.inr s)) = reference p n (decode s) := by
  rw [← Named.budget]
  apply reflects
  rintro ⟨_|⟨x,xs⟩,a⟩
  · rfl
  · cases e : p x <;> simp [denote, Named.plain, Named.reference, Forms.Loop.body, next, e]

theorem answers (p : Policy) (s : Packed) (r : Int) :
    r ∈ solution (operator (denote (Direct.packed p))) s ↔
    r ∈ solution (operator (denote (Named.packed p))) s := by
  rw [selected_iff p _ s r (fun n => direct p n s),
    selected_iff p _ s r (fun n => named p n s)]

theorem switch (p : Policy) (m n : Nat) (s : Packed) :
    Sum.map id decode (run (Named.packed p) n (run (Direct.packed p) m (.inr s))) =
      reference p (m+n) (decode s) ∧
    Sum.map id decode (run (Direct.packed p) n (run (Named.packed p) m (.inr s))) =
      reference p (m+n) (decode s) :=
  ⟨handoff p _ _ (direct p) (named p) m n s, handoff p _ _ (named p) (direct p) m n s⟩

theorem no_result (xs : List Int) (a r : Int) (h : xs ≠ []) :
    r ∉ solution (operator (denote (Direct.packed some))) (start xs a) ∧
    r ∉ solution (operator (denote (Named.packed some))) (start xs a) := by
  rw [← answers, and_self, selected_iff some _ _ r (fun n => direct some n _),
    Direct.decode_start]
  rintro ⟨n,e⟩
  obtain ⟨ys,b,k,_⟩ := forever n xs a h
  rw [k] at e
  contradiction

example :
    Sum.map id decode (run (Named.packed special) 1
      (run (Direct.packed special) 1 (.inr (start [2,5] 0)))) = .inr ([3],7) := by
  rw [(switch special 1 1 _).1, Named.decode_start]
  rfl

example : 10 ∈ solution (operator (denote (Named.packed special))) (start [2,5] 0) := by
  rw [← answers, adequate]
  exact ⟨_,Direct.delivery⟩

example : (0 : Int) ∉ solution (operator (denote (Named.packed some))) (start [3,-3] 0) :=
  (no_result [3,-3] 0 0 (by decide)).2

/-- Different valid splits of the same queue need no inverse encoding. -/
theorem change_split (p : Policy) (n : Nat) (s t : Packed) (h : decode s = decode t) :
    Sum.map id decode (run (Direct.packed p) n (.inr s)) =
      Sum.map id decode (run (Named.packed p) n (.inr t)) := by
  rw [direct, named, h]

private def left : Packed := (⟨([2],[4,5]), by simp [Sequences.Symmetric.Inv]⟩,11)
private def right : Packed := (⟨([2,5],[4]), by simp [Sequences.Symmetric.Inv]⟩,11)

example (n : Nat) :
    left.1.val ≠ right.1.val ∧
    Sum.map id decode (run (Direct.packed special) n (.inr left)) =
      Sum.map id decode (run (Named.packed special) n (.inr right)) :=
  ⟨by decide,change_split special n left right rfl⟩

/-- Moving the inserted job to the front can hide an error at completion. -/
example :
    reference special 1 ([2,5],0) ≠ .inr ([3,5],2) ∧
    reference special 3 ([3,5],2) = reference special 4 ([2,5],0) :=
  ⟨by decide,rfl⟩

end Comparison
