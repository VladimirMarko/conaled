import Examples.StyleArchive

/-! A single unknown cut in an ordered journal of committed captures. -/
namespace StyleRepair.Publication.Switch
open Durability Durability.Publication Evolution Evidence Incremental.Future

def switched (j : Exact.Journal) (c : Nat) : Book :=
  (j.take c).map (History.evaluate original) ++ (j.drop c).map (History.evaluate current)

def rank (j : Exact.Journal) (c : Nat) := (j.take c).countP differs

theorem rank_le (j : Exact.Journal) (c : Nat) : rank j c ≤ j.countP differs := by
  have h := List.countP_append (p := differs) (l₁ := j.take c) (l₂ := j.drop c)
  rw [List.take_append_drop] at h
  unfold rank
  omega

theorem every_rank (j : Exact.Journal) (r : Nat) (h : r ≤ j.countP differs) :
    ∃ c ≤ j.length, rank j c = r := by
  induction j generalizing r with
  | nil => exact ⟨0, le_rfl, (Nat.eq_zero_of_le_zero h).symm⟩
  | cons q j ih =>
    cases r with
    | zero => exact ⟨0, Nat.zero_le _, rfl⟩
    | succ r =>
      by_cases d : differs q
      · rw [List.countP_cons_of_pos d] at h
        obtain ⟨c,hc,eq⟩ := ih r (Nat.le_of_succ_le_succ h)
        exact ⟨c+1, Nat.succ_le_succ hc, by
          rw [rank, List.take_succ_cons, List.countP_cons_of_pos d, ← rank, eq]⟩
      · rw [List.countP_cons_of_neg d] at h
        obtain ⟨c,hc,eq⟩ := ih (r+1) h
        exact ⟨c+1, Nat.succ_le_succ hc, by
          rw [rank, List.take_succ_cons, List.countP_cons_of_neg d]; exact eq⟩

def pattern (m r : Nat) := List.replicate r true ++ List.replicate (m-r) false

private theorem size (m r : Nat) (h : r ≤ m) : (pattern m r).length = m := by
  simp [pattern, Nat.add_sub_of_le h]

private theorem first (m : Nat) : (List.replicate m false).head?.getD false = false := by
  cases m <;> rfl

theorem full_pattern (j : Exact.Journal) (c : Nat) :
    full j (pattern (j.countP differs) (rank j c)) = switched j c := by
  induction j generalizing c with
  | nil => simp [full, align, place, switched]
  | cons q j ih =>
    rw [full_cons]
    cases c with
    | zero =>
      specialize ih 0
      by_cases d : differs q <;>
        simp [switched, rank, pattern, d, List.replicate_succ,
          first, produced, History.evaluate, keep] at ih ⊢ <;> exact ih
    | succ c =>
      by_cases d : differs q
      · rw [rank, List.take_succ_cons, List.countP_cons_of_pos d, List.countP_cons_of_pos d]
        simp only [pattern, Nat.succ_sub_succ_eq_sub, List.replicate_succ, List.cons_append,
          ite_eq_left d, List.tail_cons]
        rw [← pattern, ← rank, ih]
        rfl
      · have eq := (check_iff q.payload).mp (by simpa [differs] using d)
        have all (b : Bool) : produced q.payload b = original q.payload := by simp [produced, eq]
        rw [rank, List.take_succ_cons, List.countP_cons_of_neg d, List.countP_cons_of_neg d,
          all, ite_eq_right d, ← rank, ih]
        rfl

/-- Only crossings of incompatible captures affect future observations. -/
theorem observe_cut_iff {j : Exact.Journal} (u : Unique j) (c d : Nat) :
    observe (switched j c) = observe (switched j d) ↔ rank j c = rank j d := by
  rw [← full_pattern, ← full_pattern,
    independent u (size _ _ (rank_le j c)) (size _ _ (rank_le j d))]
  constructor
  · intro h
    simpa [pattern, List.count_append, List.count_replicate] using
      congrArg (List.count true) h
  · intro h; rw [h]

theorem minimum {j : Exact.Journal} (u : Unique j) {W : Type} (code : Nat → W) :
    Refines code (observe ∘ switched j) ↔ Refines code (rank j) :=
  ⟨fun h _ _ eq => (observe_cut_iff u _ _).mp (h eq),
   fun h _ _ eq => (observe_cut_iff u _ _).mpr (h eq)⟩

/-- Restore the per-entry reader flags once, using a trusted alignment
and the number of incompatible entries committed before the switch. -/
def reconstruct (guide : Flags) (r : Nat) :=
  place guide (pattern (guide.countP fun e => e.payload.2) r)

theorem restore (j : Exact.Journal) (c : Nat) :
    (reconstruct (align j) (rank j c)).map (Evidence.decode recover) = switched j c := by
  unfold reconstruct
  rw [align, List.countP_map]
  exact full_pattern j c

theorem recovery (j : Exact.Journal) (c : Nat) (xs : List Exact.Attempt) :
    let t := Exact.runAll (deliver recover false) (reconstruct (align j) (rank j c)) xs
    Exact.runAll Remote.spec (switched j c) xs = (t.1, t.2.map (Evidence.decode recover)) := by
  rw [← restore]
  exact history recover false recover_false _ _

theorem reads (j : Exact.Journal) (c : Nat) (xs : List Exact.Attempt) (k : Nat × Nat) :
    read recover (Exact.runAll (deliver recover false) (reconstruct (align j) (rank j c)) xs).2 k =
      display (Exact.runAll Remote.spec (switched j c) xs).2 k := by
  rw [recovery, read_eq]

theorem unique_after {j : Exact.Journal} (u : Unique j) (c : Nat) (xs : List Exact.Attempt) :
    Unique (Exact.runAll Remote.spec (switched j c) xs).2 := by
  apply Unique.history
  rw [← full_pattern]
  generalize pattern _ _ = bits
  have h : Unique ((full j bits).map History.request) := by rw [captures]; exact u
  simpa only [Unique, List.map_map] using! h

end StyleRepair.Publication.Switch
