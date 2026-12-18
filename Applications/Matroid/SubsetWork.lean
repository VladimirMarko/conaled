module

public import Applications.Matroid.SubsetOptimal

/-! # The array invariant and size of subset order search -/
@[expose] public section

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SubsetOrder
variable {E : Type*} {n : ℕ} (p : E ≃ Fin n) (step : List E → ℕ → ℕ)

theorem build_succ (k : ℕ) (extra : Extra E := free) :
    build p step (k+1) extra = (build p step k extra).push (row p step (build p step k extra) k extra) := by
  simp [build,List.range_succ]

theorem build_size (k : ℕ) (extra : Extra E := free) : (build p step k extra).size = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [build_succ p step k extra,Array.size_push,ih]

theorem choices_le (m : ℕ) : (members p m).length ≤ n := by
  rw [members,List.length_map]
  exact List.length_filter_le _ _ |>.trans (by simp)

/-- Total predecessor reads over the table. Each selected bit gives one read. -/
theorem reads_le (k : ℕ) :
    ((List.range k).map (fun m ↦ (members p m).length)).sum ≤ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,Nat.succ_mul]
    exact Nat.add_le_add ih (choices_le p k)

private theorem getD {t : Array (Entry E)} {i : ℕ} (h : i < t.size) :
    t.getD i empty = t[i] := by
  unfold Array.getD
  rw [dite_eq_left h]
  rfl

variable {step} {extra : Extra E} {total : List E → ℕ → ℕ}

theorem charged_invariant (law : Charges step extra total) (k : ℕ) :
    ∀ m < k, Optimal total (members p m) ((build p step k extra).getD m empty) := by
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    rw [build_succ p step k extra,getD (by rw [Array.size_push,build_size p step k extra]; exact hm)]
    by_cases h : m < k
    · have ht : m < (build p step k extra).size := by rwa [build_size p step k extra]
      rw [Array.getElem_push_lt ht,← getD ht]
      exact ih _ h
    have he : m = k := by omega
    subst m
    have hl := build_size p step k extra
    rw [Array.getElem_push, dite_eq_right (by omega)]
    exact charged_row p law _ k ih

theorem solve_charged (law : Charges step extra total) :
    Optimal total (members p (2^n-1)) (solve p step extra) :=
  charged_invariant p law _ _ (Nat.sub_lt (by exact Nat.pow_pos (by decide)) (by decide))

theorem invariant (law : Law step) (k : ℕ) :
    ∀ m < k, Optimal step (members p m) ((build p step k).getD m empty) :=
  charged_invariant p law.charges k

theorem solve_optimal (law : Law step) : Optimal step (members p (2^n-1)) (solve p step) :=
  solve_charged p law.charges

end Applications.Matroid.SubsetOrder
