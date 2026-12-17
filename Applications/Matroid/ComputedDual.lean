import Applications.Matroid.StoredCoordinates
import Applications.Matroid.ContainingMask

/-! # Executable dual matrices on the original label type -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.ColumnReduction
open FieldPlucker Function Set
variable {k E : Type*} [Field k] [DecidableEq k] [DecidableEq E] {r n : ℕ}
  (p : E ≃ Fin n) (v : E → Fin r → k) (xs : List E)

/-- The chosen order for the free variables. Repeated labels occur once. -/
def freeLabels : List E :=
  let pivots := (recover p v xs).pivots.map Prod.fst
  xs.dedup.filter (fun e ↦ decide (e ∉ pivots))

local notation "ds" => freeLabels p v xs

/-- Store one fundamental dependency per free variable. Pass the returned
table to readDual once and reuse it across queries. -/
def computedDual : Vector (Vector k n) (ds).length :=
  let s := recover p v xs
  let pivots := s.pivots.map Prod.fst
  let free := xs.dedup.filter (fun e ↦ decide (e ∉ pivots))
  Vector.ofFn fun i ↦
    let e := free.get i
    let a := (s.run (v e)).coeff
    Vector.ofFn fun j ↦ (if j = p e then 1 else 0) - a.get j

def readDual {m : ℕ} (rows : Vector (Vector k n) m) (e : E) (i : Fin m) : k :=
  (rows.get i).get (p e)

local notation "w" => readDual p (computedDual p v xs)

theorem mem_freeLabels (e : E) : e ∈ ds ↔ e ∈ xs ∧ e ∉ orderedBasis v xs := by
  rw [← recover_pivots p v xs]
  simp [freeLabels]

theorem freeLabels_nodup : (ds).Nodup := (List.nodup_dedup xs).filter _

theorem computedDual_row (i : Fin (ds).length) :
    (fun e ↦ w e i) = Pi.single ((ds).get i) 1 - coordinates p v xs (v ((ds).get i)) := by
  funext e
  simp only [readDual,computedDual,Recovery.get_ofFn,coordinates,Decomposition.read,Pi.sub_apply,Pi.single_apply,
    p.injective.eq_iff,freeLabels]

variable [Fintype E]

theorem computedDual_identity (i j : Fin (ds).length) :
    w ((ds).get i) j = if i = j then 1 else 0 := by
  obtain ⟨hx,_⟩ := (mem_freeLabels p v xs _).mp ((ds).get_mem j)
  have hi := ((mem_freeLabels p v xs _).mp ((ds).get_mem i)).2
  have hs := (coordinates_spec p v xs (Submodule.subset_span
    (mem_image_of_mem v (show (ds).get j ∈ labels xs from hx)))).2
  have hz := notMem_support.mp (mt (@hs ((ds).get i)) hi)
  have h := congrFun (computedDual_row p v xs j) ((ds).get i)
  rw [h,Pi.sub_apply,hz,sub_zero,Pi.single_apply]
  simp only [(List.nodup_iff_injective_get.mp (freeLabels_nodup p v xs)).eq_iff]

/-- Even a rank-deficient presentation produces a full-row-rank dual. -/
theorem computedDual_full : ∃ b, minor w b ≠ 0 := by
  refine ⟨(ds).get,?_⟩
  have h : Matrix.of (fun i j ↦ w ((ds).get i) j) = 1 := by
    ext i j
    exact (computedDual_identity p v xs i j).trans Matrix.one_apply.symm
  change (Matrix.of (fun i j ↦ w ((ds).get i) j)).det ≠ 0
  rw [h,Matrix.det_one]
  exact one_ne_zero

/-- Shorten a linear code to a set of labels, retaining zeros on the
other labels so the result still lives in the original ambient space. -/
noncomputable def shorten (C : Submodule k (E → k)) (S : Set E) : Submodule k (E → k) :=
  (C ⊓ LinearMap.ker (eraseCoordinates k S)).copy {x | x ∈ C ∧ support x ⊆ S} (by
    ext x
    exact and_congr_right' (mem_ker_eraseCoordinates S).symm)

omit [DecidableEq k] [DecidableEq E] [Fintype E] in
theorem shorten_eq (C : Submodule k (E → k)) (S : Set E) :
    shorten C S = C ⊓ LinearMap.ker (eraseCoordinates k S) :=
  Submodule.copy_eq _ _ _

/-- Every rejected column gives a dependency supported on the input labels. -/
theorem fundamental_mem {e : E} (he : e ∈ xs) :
    Pi.single e 1 - coordinates p v xs (v e) ∈ shorten (dependencySpace v) (labels xs) := by
  have hc := coordinates_spec p v xs (Submodule.subset_span
    (mem_image_of_mem v (show e ∈ labels xs from he)))
  constructor
  · change columnMap v _ = 0
    rw [map_sub,Recovery.columnMap_single,hc.1,sub_self]
  apply (support_sub _ _).trans
  refine union_subset ?_ (hc.2.trans (orderedBasis_span v xs).1)
  intro i hi
  by_cases h : i = e
  · exact h.symm ▸ he
  exact (hi (by simp [h])).elim

theorem computedDual_dependency (i : Fin (ds).length) :
    (fun e ↦ w e i) ∈ dependencySpace v := by
  rw [computedDual_row]
  exact (fundamental_mem p v xs ((mem_freeLabels p v xs _).mp ((ds).get_mem i)).1).1

/-- On a partial list the computed rows generate exactly those dependencies
that vanish off the list. -/
theorem computedDual_shorten : rowSpace w = shorten (dependencySpace v) (labels xs) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (fun e ↦ w e i) ∈ shorten (dependencySpace v) (labels xs)
    rw [computedDual_row]
    exact fundamental_mem p v xs ((mem_freeLabels p v xs _).mp ((ds).get_mem i)).1
  rw [rowSpace_finrank _ (computedDual_full p v xs)]
  have hr : Injective (readCoordinates (shorten (dependencySpace v) (labels xs)) (range (ds).get)) := by
    rw [injective_read_iff]
    intro x hx hz
    apply (linearIndepOn_iff_dependency v _).mp (orderedBasis_indep v xs) _ hx.1
    intro e he
    by_contra hn
    exact he (hz e (List.mem_iff_get.mp ((mem_freeLabels p v xs e).mpr ⟨hx.2 he,hn⟩)))
  have h := finrank_le_ncard_of_read _ _ hr
  rwa [ncard_range_of_injective (List.nodup_iff_injective_get.mp (freeLabels_nodup p v xs)),
    Nat.card_fin] at h

variable (hc : ∀ e, e ∈ xs)
include hc

theorem computedDual_rowSpace : rowSpace w = dependencySpace v := by
  rw [computedDual_shorten]
  exact le_antisymm (fun _ h ↦ h.1) (fun _ h ↦ ⟨h,fun {e} _ ↦ hc e⟩)

theorem freeLabels_length (hv : ∃ b, minor v b ≠ 0) :
    (ds).length = Fintype.card E - r := by
  rw [← dependencySpace_finrank v hv,← computedDual_rowSpace p v xs hc,
    rowSpace_finrank _ (computedDual_full p v xs)]

/-- A generator matrix becomes a parity check matrix for its dual,
with no independence requirement on the original rows. -/
theorem computedDual_check : dependencySpace w = rowSpace v := by
  rw [← rowSpace_orthogonal,computedDual_rowSpace p v xs hc,← rowSpace_orthogonal]
  exact RankSubspace.dual_dual_val (⟨rowSpace v,rfl⟩ :
    RankSubspace k E (Module.finrank k (rowSpace v)))

/-- The second call may use a different enumeration and covering list. -/
theorem double_dual_rowSpace {m : ℕ} (q : E ≃ Fin m) (ys : List E) (hy : ∀ e, e ∈ ys) :
    rowSpace (readDual q (computedDual q w ys)) = rowSpace v := by
  rw [computedDual_rowSpace q w ys hy,computedDual_check p v xs hc]

omit hc [Fintype E] in
/-- On pivot labels the dual block is the negative transpose of the
basis coefficients. The block on the free labels is the identity. -/
theorem computedDual_pivot {e : E} (he : e ∈ orderedBasis v xs) (j : Fin (ds).length) :
    w e j = -coordinates p v xs (v ((ds).get j)) e := by
  have h : e ≠ (ds).get j := by
    intro h
    exact ((mem_freeLabels p v xs _).mp ((ds).get_mem j)).2 (h ▸ he)
  rw [congrFun (computedDual_row p v xs j) e,Pi.sub_apply,Pi.single_eq_of_ne h,zero_sub]

/-- Prepare the table once. The scan for each new weight vector only
reads stored entries and uses the Gram block of the dual. -/
theorem optimalContainingMask_eq_computedDual (hv : ∃ b, minor v b ≠ 0) (cost : E → ℤ)
    (ys : List E) (hy : ∀ e, e ∈ ys) :
    labels (optimalContainingMask p v cost ys) = labels (optimalMask w cost ys) :=
  optimalContainingMask_eq_dual p v cost ys hv hy _ (computedDual_full p v xs)
    (computedDual_rowSpace p v xs hc)

/-- Package the runtime row count together with the stored matrix, so
downstream scans need not compute the type index by replaying elimination. -/
def prepareDual : Σ m, Vector (Vector k n) m :=
  let a := (computedDual p v xs).toArray
  ⟨a.size,⟨a,rfl⟩⟩

omit hc [Fintype E] in
theorem prepareDual_eq :
    prepareDual p v xs = ⟨(ds).length,computedDual p v xs⟩ := by
  suffices ∀ {m} (a : Vector (Vector k n) m),
      (⟨a.toArray.size,⟨a.toArray,rfl⟩⟩ : Σ j, Vector (Vector k n) j) = ⟨m,a⟩ from
    this (computedDual p v xs)
  rintro m ⟨a,rfl⟩
  rfl

/-- The same prepared table handles arbitrary costs and tie orders. -/
def solvePrepared (table : Σ m, Vector (Vector k n) m) (cost : E → ℤ) (ys : List E) : List E :=
  optimalMask (readDual p table.2) cost ys

theorem solvePrepared_eq (hv : ∃ b, minor v b ≠ 0) (cost : E → ℤ)
    (ys : List E) (hy : ∀ e, e ∈ ys) :
    labels (solvePrepared p (prepareDual p v xs) cost ys) =
      labels (optimalContainingMask p v cost ys) := by
  rw [prepareDual_eq]
  exact (optimalContainingMask_eq_computedDual p v xs hc hv cost ys hy).symm

theorem solvePrepared_odd (u : E → Fin r → ZMod 2) (hu : ∃ b, minor u b ≠ 0)
    (cost : E → ℤ) (ys : List E) (hy : ∀ e, e ∈ ys) :
    labels (solvePrepared p (prepareDual p u xs) cost ys) ∈
      Optimization.minimizers {T | Odd (containingCount (columnMatroid u hu) T)} (labelCost cost) := by
  rw [solvePrepared_eq p u xs hc hu cost ys hy]
  exact optimalContainingMask_odd p cost ys hy u hu

end Applications.Matroid.ColumnReduction
