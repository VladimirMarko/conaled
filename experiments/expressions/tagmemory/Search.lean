import Minimum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

namespace PolicySearch

variable {I X Y Z : Type}

abbrev Table (I : Type) (n : Nat) := Fin n × (Fin n → I → Fin n) × (Fin n → Bool)

def machine {n : Nat} (t : Table I n) : Monitor I (Fin n) where
  start := t.1
  next := t.2.1
  nullable := t.2.2

def reindex {n : Nat} (q : Monitor I Z) (e : Z ≃ Fin n) : Table I n :=
  (e q.start, fun z i => e (q.next (e.symm z) i), fun z => q.nullable (e.symm z))

theorem reindex_ok {n : Nat} (q : Monitor I Z) (e : Z ≃ Fin n) (w : List I) :
    (machine (reindex q e)).answer w = q.answer w := by
  have h (z : Z) : w.foldl (machine (reindex q e)).next (e z) = e (w.foldl q.next z) := by
    induction w generalizing z with
    | nil => rfl
    | cons i w ih =>
      simp only [List.foldl_cons, machine, reindex, Equiv.symm_apply_apply] at ih ⊢
      exact ih _
  unfold Monitor.answer
  rw [show (machine (reindex q e)).start = e q.start from rfl, h]
  simp [machine, reindex]

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] (a : Monitor I X) (b : Monitor I Y)

def solutions (n : Nat) : Finset (Table I n) :=
  Finset.univ.filter fun t => agree a b (machine t) = true

theorem feasible_iff (n : Nat) : (solutions a b n).Nonempty ↔
    ∃ q : Monitor I (Fin n), Covers a b q := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨machine t, (agree_iff ..).mp (Finset.mem_filter.mp ht).2⟩
  · rintro ⟨q,h⟩
    exact ⟨(q.start,q.next,q.nullable),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (agree_iff a b q).mpr h⟩⟩


theorem has_table [Fintype Z] (q : Monitor I Z) (h : Covers a b q) :
    (solutions a b (Fintype.card Z)).Nonempty := by
  let t := reindex q (Fintype.equivFin Z)
  refine (feasible_iff ..).mpr ⟨machine t,fun w accepted => ?_⟩
  rw [reindex_ok]
  exact h w accepted

def feasible : Finset Nat :=
  (Finset.range (Fintype.card Y + 1)).filter (fun n => (solutions a b n).Nonempty)

theorem exists_size : (feasible a b).Nonempty :=
  ⟨Fintype.card Y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
    has_table a b b (fun _ _ => rfl)⟩⟩

def minimumSize := (feasible a b).min' (exists_size a b)

theorem attained : ∃ q : Monitor I (Fin (minimumSize a b)), Covers a b q :=
  (feasible_iff ..).mp (Finset.mem_filter.mp (Finset.min'_mem _ (exists_size a b))).2

theorem least_le [Fintype Z] (q : Monitor I Z) (h : Covers a b q) :
    minimumSize a b ≤ Fintype.card Z := by
  by_cases small : Fintype.card Z ≤ Fintype.card Y
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le small),has_table a b q h⟩)
  · have bounded := Finset.mem_range.mp (Finset.mem_filter.mp
      (Finset.min'_mem _ (exists_size a b))).1
    unfold minimumSize
    omega

end PolicySearch
