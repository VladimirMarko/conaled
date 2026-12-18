import QueueInput

namespace Direct
open QueueInput PartialLoop SelectedFixedPoint

def plainStep (p : Policy) : Raw → Int ⊕ Raw
  | ([], a) => .inl a
  | (x :: xs, a) =>
    match p x with
    | none => .inr (xs, a + x)
    | some y => .inr (xs ++ [y], a + x)

def packedStep (p : Policy) (s : Packed) : Int ⊕ Packed :=
  match peek s.1 with
  | none => .inl s.2
  | some x =>
    match p x with
    | none => .inr (pop s.1, s.2)
    | some y => .inr (push (pop s.1) y, s.2 + y)

def plain (p : Policy) : Body Raw Int Raw :=
  .branch (plainStep p) (.done id) (.jump id)

def packed (p : Policy) : Body Packed Int Packed :=
  .branch (packedStep p) (.done id) (.jump id)

theorem decode_start (xs : List Int) (a : Int) : decode (start xs a) = (xs, a) := by
  simp [decode, start, view_make]

theorem square (p : Policy) (s : Packed) :
    denote (plain p) (decode s) = Sum.map id decode (denote (packed p) s) := by
  cases h : view s.1 with
  | nil => simp [plain, packed, denote, decode, plainStep, packedStep, peek_view, h]
  | cons x xs =>
    cases hp : p x <;>
      simp [plain, packed, denote, decode, plainStep, packedStep, peek_view,
        h, hp, view_push, view_pop, List.sum_append] <;> omega

theorem sessions (p : Policy) (ns : List Nat) (s : Packed) :
    ns.foldl (fun z n => run (plain p) n z) (.inr (decode s)) =
      Sum.map id decode (run (packed p) ns.sum (.inr s)) := by
  rw [cuts]
  exact transport _ _ _ (square p) _ _

theorem answers (p : Policy) (s : Packed) (a : Int) :
    a ∈ solution (operator (denote (plain p))) (decode s) ↔
      a ∈ solution (operator (denote (packed p))) s := by
  rw [adequate, adequate]
  apply exists_congr
  intro n
  rw [transport _ _ _ (square p)]
  cases run (packed p) n (.inr s) <;> simp

theorem residual :
    Sum.map id decode (run (packed special) 1 (.inr (start [2,5] 0))) =
      .inr ([5,3], 2) := by
  have h := sessions special [1] (start [2,5] 0)
  rw [decode_start] at h
  exact h.symm.trans (by rfl)

theorem delivery :
    run (packed special) [1,0,2,1].sum (.inr (start [2,5] 0)) = .inl 10 := by
  have h := sessions special [1,0,2,1] (start [2,5] 0)
  rw [decode_start] at h
  have e : Sum.map id decode (run (packed special) [1,0,2,1].sum
      (.inr (start [2,5] 0))) = .inl 10 := h.symm.trans (by rfl)
  cases hr : run (packed special) [1,0,2,1].sum (.inr (start [2,5] 0)) <;>
    rw [hr] at e <;> simp at e
  exact congrArg Sum.inl e

/-- Keep the inserted 3 in the queue but leave credit at 7. -/
theorem missing_credit :
    let s := start [2,5] 0
    denote (plain special) (decode s) ≠
      Sum.map id decode (.inr (push (pop s.1) 3, s.2)) := by
  change (Sum.inr ([5,3], 2) : Int ⊕ Raw) ≠ .inr ([5,3], -1)
  decide

theorem suspended (n : Nat) :
    run (plain (fun x => some x)) n (.inr ([0], 0)) = .inr ([0], 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tick]; exact ih

theorem no_delivery (n : Nat) (a : Int) :
    run (packed (fun x => some x)) n (.inr (start [0] 0)) ≠ .inl a := by
  have h := sessions (fun x => some x) [n] (start [0] 0)
  simp only [List.foldl_cons, List.foldl_nil, decode_start, suspended,
    List.sum_cons, List.sum_nil, Nat.add_zero] at h
  intro e
  rw [e] at h
  contradiction

theorem never (a : Int) :
    a ∉ solution (operator (denote (packed (fun x => some x)))) (start [0] 0) := by
  rw [← answers, decode_start, adequate]
  rintro ⟨n, h⟩
  rw [suspended] at h
  contradiction

end Direct
