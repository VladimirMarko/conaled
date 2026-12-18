import Applications.Matroid.SyndromeOptimal

/-! # Exact live table sizes and candidate counts -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.SyndromeDecoder
open Set Module ColumnReduction FieldPlucker
variable {E : Type*} [Fintype E] {n r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → Bit)
  (cost : E → Bit → ℤ) {xs es : List E} {table : List (Node E r)}

theorem reached (h : Invariant v cost xs table) :
    {z | ∃ x ∈ table, x.syndrome.get = z} = Set.range (stateValue v (labels xs)) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨w,hw,hr⟩ := h.sound x hx
    exact ⟨codeState (dependencySpace v) (labels xs) ⟨w,hw⟩,
      (stateValue_codeState v (labels xs) ⟨w,hw⟩).trans hr.1.symm⟩
  rintro ⟨s,rfl⟩
  obtain ⟨w,rfl⟩ := codeState_surjective (dependencySpace v) (labels xs) s
  obtain ⟨x,hx,he,_⟩ := h.dominates w.val w.property
  exact ⟨x,hx,he.trans (stateValue_codeState v (labels xs) w).symm⟩

/-- There is no padding for unreachable syndrome vectors. -/
theorem state_bound (h : Invariant v cost xs table) :
    table.length = 2 ^ finrank Bit (CodeState (dependencySpace v) (labels xs)) := by
  classical
  let zs := table.map fun x ↦ x.syndrome.get
  have hd : zs.Nodup := by
    have hi : Function.Injective (fun a : Vector Bit r ↦ a.get) :=
      fun _ _ he ↦ Vector.ext fun j hj ↦ congrFun he ⟨j,hj⟩
    simpa only [List.map_map,Function.comp_def] using h.unique.map hi
  have he : (zs.toFinset : Set (Fin r → Bit)) = Set.range (stateValue v (labels xs)) := by
    rw [← reached v cost h]
    ext z
    simp [zs]
  have hc := Nat.card_congr (Equiv.ofInjective _ (stateValue_injective v (labels xs)))
  rw [← he,Nat.card_coe_set_eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup hd,
    Module.natCard_eq_pow_finrank (K := Bit),Nat.card_eq_fintype_card,ZMod.card] at hc
  simpa only [zs,List.length_map] using hc.symm

omit [Fintype E] in
theorem candidates_length (l : Layer E r) (ys : List (Node E r)) :
    (candidates cost l ys).length = 2 * ys.length := by
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    change ([advance cost l x 0,advance cost l x 1] ++ candidates cost l ys).length = _
    rw [List.length_append,ih,List.length_cons]
    simp; omega

/-- Stop the scan after a prescribed prefix. Suffix feasibility still
uses the entire remaining order. -/
theorem advance_prefix (ys : List E) (hd : (ys ++ es).Nodup)
    (hc : labels (ys ++ es) = (labels xs)ᶜ) (h : Invariant v cost xs table) :
    Invariant v cost (ys.reverse ++ xs)
      (((prepare p v (ys ++ es)).take ys.length).foldl (step cost) table) := by
  induction ys generalizing xs table with
  | nil => exact h
  | cons e ys ih =>
    rw [List.cons_append] at hd hc
    obtain ⟨he,ht⟩ := next_cut hd hc
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,
      prepare,List.length_cons,List.take_succ_cons,List.foldl_cons]
    exact ih (List.nodup_cons.mp hd).2 ht
      ⟨sound_step p v cost he ht h.sound,dominates_step p v cost he ht h.dominates,winners_nodup _⟩

theorem cut_invariant (hd : (xs ++ es).Nodup) (hc : ∀ e, e ∈ xs ++ es) :
    Invariant v cost xs.reverse
      (((prepare p v (xs ++ es)).take xs.length).foldl (step cost) [initial]) := by
  have he : labels (xs ++ es) = (labels ([] : List E))ᶜ := by ext; simp [hc]
  simpa only [List.append_nil] using advance_prefix p v cost xs hd he (start v cost)

/-- Number of candidates subjected to a suffix reduction at one step. -/
theorem candidate_count (e : E) (hd : (xs ++ e :: es).Nodup) (hc : ∀ i, i ∈ xs ++ e :: es) :
    let ys := ((prepare p v (xs ++ e :: es)).take xs.length).foldl (step cost) [initial]
    (candidates cost (layer p v e es) ys).length =
      2 * 2 ^ finrank Bit (CodeState (dependencySpace v) (labels xs)) := by
  dsimp only
  rw [candidates_length,state_bound v cost (cut_invariant p v cost hd hc)]
  rw [show labels xs.reverse = labels xs by ext; simp]

theorem state_dimension_le (S : Set E) :
    finrank Bit (CodeState (dependencySpace v) S) ≤ r := by
  rw [(syndromeEquiv (dependencySpace v) S (columnMap v) rfl).finrank_eq]
  exact (Submodule.finrank_le _).trans (by rw [Module.finrank_pi,Fintype.card_fin])

section Comparisons
omit [Fintype E]

/-- Number of syndrome equality tests performed by one insertion. -/
def probes (x : Node E r) : List (Node E r) → ℕ
  | [] => 0
  | y :: ys => if x.syndrome = y.syndrome then 1 else probes x ys + 1

/-- Comparison count for the right fold, in units of vector equality. -/
def comparisons : List (Node E r) → ℕ
  | [] => 0
  | x :: xs => comparisons xs + probes x (winners xs)

theorem put_cost (x : Node E r) (ys : List (Node E r)) :
    probes x ys ≤ ys.length ∧ (put x ys).length ≤ ys.length + 1 := by
  induction ys with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons y ys ih =>
    rw [probes,put]
    split <;> simp only [List.length_cons] <;> omega

theorem comparisons_le (ys : List (Node E r)) :
    (winners ys).length ≤ ys.length ∧ 2 * comparisons ys ≤ ys.length * (ys.length - 1) := by
  induction ys with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons y ys ih =>
    have h := put_cost y (winners ys)
    change (put y (winners ys)).length ≤ _ ∧ _
    rw [comparisons,List.length_cons,Nat.add_sub_cancel,Nat.add_mul,one_mul]
    cases he : ys.length with
    | zero => rw [he] at ih; omega
    | succ n =>
      rw [he,Nat.add_sub_cancel] at ih
      rw [Nat.mul_add (n+1) n 1,mul_one]
      omega

end Comparisons

theorem step_comparisons (h : Invariant v cost xs table) (l : Layer E r) :
    let N := 2 * 2 ^ finrank Bit (CodeState (dependencySpace v) (labels xs))
    2 * comparisons ((candidates cost l table).filter fun x ↦ l.feasible x.syndrome) ≤
      N * (N - 1) := by
  intro N
  apply (comparisons_le _).2.trans
  have he : (candidates cost l table).length = N := by
    rw [candidates_length,state_bound v cost h]
  have hl := List.length_filter_le (fun x ↦ l.feasible x.syndrome) (candidates cost l table)
  exact Nat.mul_le_mul (hl.trans_eq he) (Nat.sub_le_sub_right (hl.trans_eq he) _)

end Applications.Matroid.SyndromeDecoder
