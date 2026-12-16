import Search

namespace PolicySearch

variable {I X Y Z : Type} [Fintype I] [Fintype Z] [DecidableEq Z]
  (q : Monitor I Z)

theorem has_history (z : Z) : z ∈ orbit q.next q.start ↔
    ∃ w : List I, w.foldl q.next q.start = z := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (SquareKit.FiniteGeneration.mem_iff (arity := fun _ => 1)
      (action q.next) {q.start} z).mp h
    exact ⟨_, (replay _ _ t).trans ht⟩
  · rintro ⟨w,rfl⟩
    exact reached _ _ _

def trim : Monitor I ↥(orbit q.next q.start) where
  start := ⟨_,reached q.next q.start []⟩
  next z i := ⟨q.next z i,by
    obtain ⟨w,h⟩ := (has_history q z).mp z.property
    exact (has_history q _).mpr ⟨w ++ [i],by rw [List.foldl_append,h];rfl⟩⟩
  nullable z := q.nullable z

theorem trim_ok (w : List I) : (trim q).answer w = q.answer w := by
  have h : (w.foldl (trim q).next (trim q).start).val = w.foldl q.next q.start := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w i ih =>
      rw [List.foldl_append,List.foldl_append]
      exact congrArg (fun z => q.next z i) ih
  exact congrArg q.nullable h

variable [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (a : Monitor I X) (b : Monitor I Y)

theorem no_waste (h : Covers a b q) (opt : Fintype.card Z = minimumSize a b) (z : Z) :
    ∃ w : List I, w.foldl q.next q.start = z := by
  have bound := least_le a b (trim q) (fun w hw => (h _ hw).trans (trim_ok q w).symm)
  rw [Fintype.card_coe,← opt] at bound
  apply (has_history q z).mp
  rw [Finset.eq_univ_of_card _ (Nat.le_antisymm (Finset.card_le_univ _) bound)]
  exact Finset.mem_univ _

end PolicySearch
