import Applications.Matroid.ExecutableGreedy
import Applications.Matroid.Erasure

/-! # Selecting a maximum-weight set of safely erasable labels -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.ColumnReduction
open FieldPlucker Function Set

variable {k E : Type*} [Field k] [DecidableEq k] {r : ℕ}
  (v : E → Fin r → k) (w : E → ℤ) (ys : List E)

/-- Complete a basis with the nonpositive weights clipped to zero, then
keep only profitable elements. The order of equal weights follows the list. -/
def maximumIndependent : List E :=
  (minimumBasis v (fun e ↦ -max (w e) 0) ys).filter (fun e ↦ decide (0 < w e))

variable [Fintype E] (hv : ∃ b, minor v b ≠ 0)

theorem maximumIndependent_maximum (hy : ∀ e, e ∈ ys) :
    (columnMatroid v hv).Indep (labels (maximumIndependent v w ys)) ∧
      ∀ A, (columnMatroid v hv).Indep A →
        labelCost w A ≤ labelCost w (labels (maximumIndependent v w ys)) := by
  let c := fun e ↦ -max (w e) 0
  obtain ⟨hb,hm⟩ := minimumBasis_minimum v c hv ys hy
  refine ⟨hb.indep.subset ?_,?_⟩
  · intro e he
    exact (List.mem_filter.mp he).1
  intro A ha
  obtain ⟨B,hB,hs⟩ := ha.exists_isBase_superset
  have h : labelCost w A ≤ -labelCost c B := by
    rw [labelCost,labelCost,← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro e _
    by_cases h : e ∈ A
    · simp [indicator,h,hs h,c]
    by_cases h' : e ∈ B <;> simp [indicator,h,h',c]
  refine (h.trans (neg_le_neg (hm B hB))).trans_eq ?_
  rw [labelCost,labelCost,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e ∈ minimumBasis v c ys
  · dsimp only [c] at he
    by_cases hp : 0 < w e <;> simp [indicator,maximumIndependent,c,he,hp] <;> omega
  dsimp only [c] at he
  simp [indicator,maximumIndependent,c,he]

omit [DecidableEq k] in
/-- Reading the remaining coordinates determines a codeword precisely
when the erased columns are independent, even for redundant checks. -/
theorem read_compl_iff (S : Set E) :
    Injective (readCoordinates (dependencySpace v) Sᶜ) ↔ LinearIndepOn k v S := by
  rw [injective_read_iff,linearIndepOn_iff_dependency]
  constructor
  · intro h x hx hs
    exact h x hx fun i hi ↦ notMem_support.mp (mt (@hs i) hi)
  intro h x hx hz
  exact h x hx fun {i} hi ↦ by_contra fun hn ↦ hi (hz i hn)

omit [DecidableEq k] in
theorem safe_iff_indep (S : Set E) :
    Injective (readCoordinates (dependencySpace v) Sᶜ) ↔ (columnMatroid v hv).Indep S := by
  rw [read_compl_iff,column_indep]

include hv in
/-- An optimal erasure set for a parity check matrix with independent rows. -/
theorem maximumIndependent_safe (hy : ∀ e, e ∈ ys) :
    Injective (readCoordinates (dependencySpace v) (labels (maximumIndependent v w ys))ᶜ) ∧
      ∀ A : Set E, Injective (readCoordinates (dependencySpace v) Aᶜ) →
        labelCost w A ≤ labelCost w (labels (maximumIndependent v w ys)) := by
  simp only [safe_iff_indep v hv]
  exact maximumIndependent_maximum v w ys hv hy

/-- A generator may have redundant rows. Compute its dual for the same
optimization with no rank hypothesis on the input. -/
theorem maximumIndependent_generator {n : ℕ} [DecidableEq E] (p : E ≃ Fin n)
    (hy : ∀ e, e ∈ ys) :
    let selected := labels (maximumIndependent (readDual p (computedDual p v ys)) w ys)
    Injective (readCoordinates (rowSpace v) selectedᶜ) ∧
      ∀ A : Set E, Injective (readCoordinates (rowSpace v) Aᶜ) →
        labelCost w A ≤ labelCost w selected := by
  rw [← computedDual_check p v ys hy]
  exact maximumIndependent_safe _ w ys (computedDual_full p v ys) hy

end Applications.Matroid.ColumnReduction
