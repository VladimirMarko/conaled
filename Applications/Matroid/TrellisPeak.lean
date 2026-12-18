import Applications.Matroid.TrellisOrder

/-! # Joint peak optimality over label orders and finite trellises -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.TrellisOrder
open FieldPlucker ColumnReduction FieldPlucker.CodeTrellis Module
variable {k E : Type*} [Field k] {n : ℕ} (C : Submodule k (E → k)) (e : Fin n ≃ E)

theorem suffix (i : Fin (n+1)) :
    labels ((List.ofFn e).drop i.val) = (beforeCut e i)ᶜ := by
  ext x
  simp only [mem_labels,List.mem_drop_iff_getElem,Set.mem_compl_iff,beforeCut,
    Set.mem_ofPred_eq,not_lt]
  constructor
  · rintro ⟨j,hj,h⟩
    rw [List.getElem_ofFn] at h
    subst x
    rw [Equiv.symm_apply_apply]
    exact Nat.le_add_right _ _
  intro h
  refine ⟨(e.symm x).val - i.val,by rw [List.length_ofFn]; omega,?_⟩
  rw [List.getElem_ofFn]
  exact (congrArg e (Fin.ext (Nat.add_sub_of_le h))).trans (e.apply_symm_apply x)

theorem peak_le (xs : List E) (w : ℕ) :
    price C .peak xs ≤ w ↔ ∀ i ≤ xs.length, dimension C (xs.drop i) ≤ w := by
  induction xs with
  | nil =>
    have hz : dimension C [] = 0 := by
      have he : labels ([] : List E) = ∅ := by ext; simp
      unfold dimension
      rw [he]
      exact finrank_zero_of_subsingleton
    simp [hz,price,SubsetOrder.score]
  | cons x xs ih =>
    rw [price_cons,charge,max_le_iff,ih,List.length_cons]
    constructor
    · rintro ⟨h,ht⟩ (_|i) hi
      · exact h
      exact ht i (Nat.le_of_succ_le_succ hi)
    exact fun h ↦ ⟨h 0 (Nat.zero_le _),fun i hi ↦ h (i+1) (Nat.succ_le_succ hi)⟩

variable [Fintype E]

theorem dimension_cut (i : Fin (n+1)) :
    dimension C ((List.ofFn e).drop i.val) = cutDimension e C i := by
  unfold dimension
  rw [suffix,← (complementState C (beforeCut e i)).finrank_eq,finrank_codeState]
  rfl

theorem peak_eq : price C .peak (List.ofFn e) = orderWidth e C := by
  apply le_antisymm
  · rw [peak_le,List.length_ofFn]
    intro i hi
    exact (dimension_cut C e ⟨i,Nat.lt_succ_of_le hi⟩).trans_le
      (Finset.le_sup (f := cutDimension e C) (Finset.mem_univ _))
  apply Finset.sup_le
  intro i _
  rw [← dimension_cut]
  exact (peak_le C _ _).mp le_rfl i.val (by rw [List.length_ofFn]; omega)

variable [DecidableEq E] [DecidableEq k] {r : ℕ} (p : E ≃ Fin n) (v : E → Fin r → k)

theorem peak_optimal :
    orderWidth (permutation p v .peak) (dependencySpace v) ≤ orderWidth e (dependencySpace v) := by
  rw [← peak_eq,← peak_eq,← attained]
  exact minimum p v .peak e

theorem best_trellis [Finite k] (T : CodeTrellis k n) [∀ i, Finite (T.State i)]
    (h : T.Presents e (dependencySpace v)) :
    (canonical (permutation p v .peak) (dependencySpace v)).peak ≤ T.peak := by
  refine le_trans ?_ (CodeTrellis.optimal e _ T h)
  rw [canonical_peak,canonical_peak]
  exact Nat.pow_le_pow_right Nat.card_pos (peak_optimal e p v)

end Applications.Matroid.TrellisOrder
