import Monitor

namespace PolicySearch
open SquareKit.FiniteGeneration

variable {I X : Type} (a : Monitor I X) [Fintype I] [DecidableEq X]

def accepts (s : Finset X) : Bool :=
  decide (a.start ∈ s ∧ ∀ x ∈ s, a.nullable x = true ∧ ∀ i, a.next x i ∈ s)

theorem safe (s : Finset X) (h : accepts a s = true) (w : List I) :
    a.answer w = true := by
  rw [accepts,decide_eq_true_eq] at h
  have e : w.foldl a.next a.start ∈ s := by
    induction w using List.reverseRecOn with
    | nil => exact h.1
    | append_singleton w i ih => rw [List.foldl_append]; exact (h.2 _ ih).2 i
  exact (h.2 _ e).1

theorem accepts_iff (s : Finset X) : accepts a s = true ↔
    a.start ∈ s ∧ ∀ x ∈ s, a.nullable x = true ∧ ∀ i, a.next x i ∈ s := by
  rw [accepts,decide_eq_true_eq]

variable [Fintype X]

def table := orbit a.next a.start

theorem verifies : accepts a (table a) = passes a.next a.start a.nullable := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact fun h => (criterion _ _ _).mpr (safe a _ h)
  · rw [accepts_iff,passes,decide_eq_true_eq]
    intro h
    refine ⟨reached a.next a.start [],fun x hx => ⟨h x hx,fun i => ?_⟩⟩
    exact closed (arity := fun _ => 1) (action a.next) {a.start} i
      (fun _ => x) (fun _ => hx)

def certificate (is : Enumeration I) (xs : Enumeration X) : Finset X ⊕ List I :=
  if h : passes a.next a.start a.nullable = true then .inl (table a)
  else .inr (separate a.next a.start a.nullable is xs (Bool.eq_false_iff.mpr h)).val

theorem certified (is : Enumeration I) (xs : Enumeration X) :
    match certificate a is xs with
    | .inl s => accepts a s = true
    | .inr w => a.answer w = false := by
  by_cases h : passes a.next a.start a.nullable = true
  · rw [certificate,dite_eq_left h]
    exact (verifies a).trans h
  · rw [certificate,dite_eq_right h]
    exact (separate a.next a.start a.nullable is xs (Bool.eq_false_iff.mpr h)).property

end PolicySearch
