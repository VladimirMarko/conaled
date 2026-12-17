import Applications.Matroid.ColumnReduction
import Applications.Matroid.DependencySupport

/-! # Recovering coefficients in the basis retained by stored elimination -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.ColumnReduction
open FieldPlucker Function Set
variable {k E : Type*} [Field k] [DecidableEq k] {r n : ℕ}
  (p : E ≃ Fin n) (v : E → Fin r → k)
local notation "V" => Fin r → k

/-- Retain both the residual and the coefficients of the subtracted
columns. An explicit enumeration indexes only the coefficient vector. -/
structure Decomposition (k : Type*) (r n : ℕ) where
  residual : Vector k r
  coeff : Vector k n

def Decomposition.read (a : Decomposition k r n) (e : E) : k := a.coeff.get (p e)

namespace Recovery

theorem get_ofFn {α : Type*} {m : ℕ} (g : Fin m → α) : (Vector.ofFn g).get = g := by
  funext j; simp [Vector.get]; rfl

structure State (k E : Type*) (r n : ℕ) where
  pivots : List (E × Fin r)
  run : (Fin r → k) → Decomposition k r n

def start : State k E r n :=
  ⟨[],fun x ↦ ⟨Vector.ofFn x,Vector.replicate n 0⟩⟩

def extend (e : E) (i : Fin r) (b a : Decomposition k r n) : Decomposition k r n :=
  let c := a.residual.get i / b.residual.get i
  ⟨Vector.ofFn (fun j ↦ a.residual.get j - c * b.residual.get j),
    Vector.ofFn (fun j ↦ a.coeff.get j + c * ((if j = p e then 1 else 0) - b.coeff.get j))⟩

def step (s : State k E r n) (e : E) : State k E r n :=
  let b := s.run (v e)
  match (List.finRange r).find? (fun i ↦ decide (b.residual.get i ≠ 0)) with
  | none => s
  | some i => ⟨(e,i) :: s.pivots,fun y ↦ extend p e i b (s.run y)⟩

def observe (s : State k E r n) : PivotScan.State k E r :=
  ⟨s.pivots,fun x ↦ (s.run x).residual.get⟩

theorem observe_step (s : State k E r n) (e : E) :
    observe (step p v s e) = PivotScan.step (· / ·) v .projected (observe s) e := by
  unfold PivotScan.step step
  dsimp only [observe]
  split <;> (rename_i h; rw [h])
  rfl

theorem observe_fold (s : State k E r n) (xs : List E) :
    observe (xs.foldl (step p v) s) =
      xs.foldl (PivotScan.step (· / ·) v .projected) (observe s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => rw [List.foldl_cons,ih,observe_step,List.foldl_cons]

variable [DecidableEq E]

omit [DecidableEq k] in
theorem extend_read (e : E) (i : Fin r) (b a : Decomposition k r n) :
    (extend p e i b a).read p =
      a.read p + (a.residual.get i / b.residual.get i) • (Pi.single e 1 - b.read p) := by
  funext j
  simp [Decomposition.read,extend,get_ofFn,Pi.single_apply]

variable [Fintype E]

omit [DecidableEq k] in
theorem columnMap_single (e : E) : columnMap v (Pi.single e 1) = v e := by
  funext i
  change ∑ j, v j i * (Pi.single e 1 : E → k) j = v e i
  simp [Pi.single_apply]

/-- The coefficients account for exactly the removed vector and are
supported on the retained labels. -/
def Valid (s : State k E r n) : Prop :=
  ∀ x, columnMap v ((s.run x).read p) = x - (s.run x).residual.get ∧
    support ((s.run x).read p) ⊆ labels (s.pivots.map Prod.fst)

omit [DecidableEq k] [DecidableEq E] in
theorem valid_start : Valid p v start := by
  intro x
  have hz : ((start (k := k) (E := E) (n := n)).run x).read p = 0 := by
    ext; simp [start,Decomposition.read,Vector.get]
  rw [hz,map_zero]
  change 0 = x - (Vector.ofFn x).get ∧ _
  simp [get_ofFn]

theorem valid_step {s : State k E r n} (h : Valid p v s) (e : E) :
    Valid p v (step p v s e) := by
  unfold step
  dsimp only
  split
  · exact h
  next i _ =>
    intro x
    let a := s.run x
    let b := s.run (v e)
    let c := a.residual.get i / b.residual.get i
    have hr : (extend p e i b a).residual.get = a.residual.get - c • b.residual.get := by
      funext j
      simp [extend,get_ofFn,c]
    dsimp only
    rw [extend_read,List.map_cons,labels_cons]
    constructor
    · rw [map_add,map_smul,map_sub,columnMap_single,(h x).1,(h (v e)).1,hr]
      change x - a.residual.get + c • (v e - (v e - b.residual.get)) = _
      rw [sub_sub_cancel]
      abel
    intro j hj
    by_contra hn
    rw [mem_insert_iff,not_or] at hn
    have ha := notMem_support.mp (mt (@(h x).2 j) hn.2)
    have hb := notMem_support.mp (mt (@(h (v e)).2 j) hn.2)
    exact hj (by simp [ha,hb,hn.1])

theorem valid_fold {s : State k E r n} (h : Valid p v s) (xs : List E) :
    Valid p v (xs.foldl (step p v) s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons e xs ih => exact ih (valid_step p v h e)

end Recovery
variable (xs : List E)

/-- One scan supplies a reusable decomposition function. -/
def recover : Recovery.State k E r n := xs.foldl (Recovery.step p v) Recovery.start

theorem recover_pivots :
    ((recover p v xs).pivots.map Prod.fst).reverse = orderedBasis v xs := by
  rw [← trace_labels v .projected, PivotScan.trace,List.map_reverse]
  exact congrArg (fun s ↦ (s.pivots.map Prod.fst).reverse)
    (Recovery.observe_fold p v Recovery.start xs)

theorem recover_kernel (x : V) :
    ((recover p v xs).run x).residual.get = 0 ↔ x ∈ Submodule.span k (v '' labels xs) := by
  rw [← projected_kernel]
  exact iff_of_eq (congrArg (fun s ↦ s.reduce x = 0)
    (Recovery.observe_fold p v Recovery.start xs))

/-- Basis coordinates on the input span, extended by zero outside the
chosen basis. Store the decomposition before reading individual entries. -/
def coordinates (x : V) : E → k := ((recover p v xs).run x).read p

variable [DecidableEq E] [Fintype E]

theorem coordinates_spec {x : V} (hx : x ∈ Submodule.span k (v '' labels xs)) :
    columnMap v (coordinates p v xs x) = x ∧
      support (coordinates p v xs x) ⊆ labels (orderedBasis v xs) := by
  have h := Recovery.valid_fold p v (Recovery.valid_start p v) xs x
  change columnMap v (coordinates p v xs x) = x - ((recover p v xs).run x).residual.get ∧
    support (coordinates p v xs x) ⊆ labels ((recover p v xs).pivots.map Prod.fst) at h
  rw [(recover_kernel p v xs x).mpr hx,sub_zero] at h
  rw [← recover_pivots p v xs]
  simpa [labels] using h

theorem coordinates_unique {x : V} (hx : x ∈ Submodule.span k (v '' labels xs))
    {a : E → k} (ha : columnMap v a = x) (hs : support a ⊆ labels (orderedBasis v xs)) :
    coordinates p v xs x = a := by
  obtain ⟨he,hc⟩ := coordinates_spec p v xs hx
  apply sub_eq_zero.mp
  apply (linearIndepOn_iff_dependency v _).mp (orderedBasis_indep v xs)
  · change columnMap v _ = 0
    rw [map_sub,ha,he,sub_self]
  intro e h
  by_contra hn
  exact h (by simp [notMem_support.mp (mt (@hc e) hn),notMem_support.mp (mt (@hs e) hn)])

theorem coordinates_pivot {e : E} (he : e ∈ orderedBasis v xs) :
    coordinates p v xs (v e) = Pi.single e 1 := by
  apply coordinates_unique p v xs _ (Recovery.columnMap_single v e)
  · intro i hi
    by_cases h : i = e
    · exact h.symm ▸ he
    exact (hi (by simp [h])).elim
  exact Submodule.subset_span (mem_image_of_mem _ ((orderedBasis_span v xs).1 he))

end Applications.Matroid.ColumnReduction
