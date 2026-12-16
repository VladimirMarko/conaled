import Reachable

namespace PolicySearch

variable {I X Y Z : Type} (a : Monitor I X) (b : Monitor I Y) (c : Monitor I Z)

theorem states_on (w : List I) :
    w.foldl (joint a b c).next (joint a b c).start =
      (w.foldl a.next a.start,w.foldl b.next b.start,w.foldl c.next c.start) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih]
    rfl

variable [Fintype I] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

def demand : Finset Z :=
  let j := joint a b c
  ((orbit j.next j.start).filter fun s =>
    a.nullable s.1 = true ∧ b.nullable s.2.1 = true).image (fun s => s.2.2)

theorem demand_iff (z : Z) : z ∈ demand a b c ↔
    ∃ w, a.answer w = true ∧ b.answer w = true ∧ w.foldl c.next c.start = z := by
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨r,x,y⟩ := Finset.mem_filter.mp hs
    obtain ⟨w,ht⟩ := (has_history (joint a b c) s).mp r
    rw [states_on] at ht
    subst s
    exact ⟨_,x,y,rfl⟩
  · rintro ⟨w,x,y,rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨_,Finset.mem_filter.mpr
      ⟨reached _ _ w, by rw [states_on];exact ⟨x,y⟩⟩,by rw [states_on]⟩

def labelled : Monitor I Z :=
  let yes := demand a b c
  {c with nullable := fun z => decide (z ∈ yes)}

theorem labelled_ok (ok : Covers a b c) : Covers a b (labelled a b c) := by
  intro w hw
  change b.answer w = decide (w.foldl c.next c.start ∈ demand a b c)
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,demand_iff]
  constructor
  · exact fun h => ⟨w,hw,h,rfl⟩
  · rintro ⟨u,hu,pos,e⟩
    rw [ok u hu] at pos
    rw [ok w hw]
    unfold Monitor.answer at *
    rw [← e]
    exact pos


abbrev Skeleton (I : Type) (n : Nat) := Fin n × (Fin n → I → Fin n)

def complete {n : Nat} (s : Skeleton I n) : Monitor I (Fin n) :=
  labelled a b (machine (s.1,s.2,fun _ => false))

variable [DecidableEq I]

def working (n : Nat) : Finset (Skeleton I n) :=
  Finset.univ.filter fun s => agree a b (complete a b s) = true

theorem working_iff (n : Nat) :
    (working a b n).Nonempty ↔ (solutions a b n).Nonempty := by
  rw [feasible_iff]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨_,(agree_iff ..).mp (Finset.mem_filter.mp hs).2⟩
  · rintro ⟨q,h⟩
    refine ⟨(q.start,q.next),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact (agree_iff ..).mpr (labelled_ok a b q h)

end PolicySearch
