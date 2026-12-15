import Alternative
open Alternative Starter

namespace CutControls

theorem zero_word {x : Word} (h : true ∉ x) :
    x = List.replicate x.length false := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    cases b with
    | true => simp at h
    | false =>
      simp at h
      exact congrArg (List.cons false) (ih h)

theorem zero_commute {x z : Word} (hx : true ∉ x) (hz : true ∉ z) :
    x ++ z = z ++ x := by
  rw [zero_word hx, zero_word hz, ← List.replicate_add, ← List.replicate_add, Nat.add_comm]

def reversed : Term Input :=
  .cut (.cat (.var .x) (.var .y)) (.cat (.var (.inr .x)) (.var (.inl ())))
    (.peel (.var (.inl .after)) (.cat (.var (.inl .before)) (.var (.inr .y)))
      (.cat (.var (.inl .tail))
        (.cat (.var (.inr (.inl .before)))
          (.cat (.var (.inl .head)) (.var (.inr (.inr .x)))))))

theorem distinct : reversed ≠ cutSource := by
  intro h
  cases h

theorem indistinguishable (x y : Word) :
    emit reversed (push ∘ valuation (x,y)) [] = cutEntry.execute (x,y) := by
  rw [agreement, cut_installed]
  change (match split (x ++ y) with
    | none => x ++ (x ++ y)
    | some (a,b) => match b with
      | [] => a ++ y
      | h :: t => t ++ (a ++ ([h] ++ x))) = _
  unfold cutAnswer
  cases h : Alternative.split (x ++ y) with
  | none =>
    have hz := (split_none _).mp h
    exact zero_commute (fun hx => hz (List.mem_append_left _ hx)) hz
  | some p =>
    obtain ⟨a,b⟩ := p
    cases b <;> rfl

theorem at_end :
    cutEntry.execute ([],[false,false,true]) = [false,false,false,false,true] :=
  cut_success _ _ [false,false] [] (by decide) rfl

theorem at_start :
    cutEntry.execute ([true],[false,true,true]) = [true,true,false,true] :=
  cut_success _ _ [] [false,true,true] (by decide) rfl

#print axioms cutEntry
#print axioms cut_success
#print axioms cut_failure
#print axioms indistinguishable
#print axioms distinct
#check @scan_eq
#check @cut_installed
#check @cut_success
#check @cut_failure
end CutControls
