import Applications.Matroid.PivotScan
import Applications.Matroid.ColumnGeometry
import Applications.Matroid.GreedyBasis

/-! # Executable pivot reduction for labelled columns -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.ColumnReduction
open Set
variable {k E : Type*} [Field k] {r : ℕ}
local notation "V" => Fin r → k

private def eliminate (b : V) (i : Fin r) : V →ₗ[k] V where
  toFun x := (x - (x i / b i) • b)
  map_add' x y := by simp [add_div,add_smul]; abel
  map_smul' a x := by simp [smul_sub,mul_div_assoc,mul_smul]

/-- Return stored entries at each pivot. Keeping a function for each
entry can recompute the entire earlier reduction on each lookup. -/
private structure Reduction (k : Type*) [Field k] (r : ℕ) where
  run : (Fin r → k) → Vector k r
  linear : ∃ f : (Fin r → k) →ₗ[k] (Fin r → k), ∀ x, (run x).get = f x

private def extend (R : Reduction k r) (b : Vector k r) (i : Fin r) : Reduction k r where
  run := PivotScan.vectorExtend (· / ·) R.run b i
  linear := by
    obtain ⟨f,hf⟩ := R.linear
    refine ⟨(eliminate b.get i).comp f, fun y => ?_⟩
    rw [LinearMap.comp_apply,← hf]
    funext j
    simp [PivotScan.vectorExtend,Vector.get,eliminate]
    rfl

private structure State (k E : Type*) [Field k] (r : ℕ) where
  chosen : List E
  reduce : Reduction k r

private def start : State k E r :=
  ⟨[], ⟨Vector.ofFn,LinearMap.id,by intro x; funext i; simp [Vector.get]; rfl⟩⟩

variable [DecidableEq k] (v : E → Fin r → k)

private def step (s : State k E r) (e : E) : State k E r :=
  let b := s.reduce.run (v e)
  match (List.finRange r).find? (fun i => decide (b.get i ≠ 0)) with
  | none => s
  | some i => ⟨e :: s.chosen, extend s.reduce b i⟩

/-- Scan left to right, retaining exactly the columns that increase the span. -/
def orderedBasis (xs : List E) : List E :=
  (xs.foldl (step v) start).chosen.reverse

/-- Test the set of labels in a list. Repetitions of one label are harmless. -/
def independent [DecidableEq E] (xs : List E) : Bool :=
  let ys := orderedBasis v xs
  xs.all (fun e => decide (e ∈ ys))

/-- The labelled set observed by the matroid, forgetting order and multiplicity. -/
def labels (xs : List E) : Set E := {e | e ∈ xs}

@[simp] theorem mem_labels {xs : List E} {e : E} : e ∈ labels xs ↔ e ∈ xs := Iff.rfl

@[simp] theorem labels_cons (e : E) (xs : List E) :
    labels (e :: xs) = insert e (labels xs) := by ext; simp

@[simp] theorem labels_nil : labels ([] : List E) = ∅ := by ext; simp

omit [DecidableEq k] in
private theorem eliminate_eq_zero (b : V) (i : Fin r) (hi : b i ≠ 0) (x : V) :
    eliminate b i x = 0 ↔ ∃ a : k, x = a • b := by
  change x - (x i / b i) • b = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨a,rfl⟩
    simp [hi]

private structure Valid (s : State k E r) : Prop where
  nodup : s.chosen.Nodup
  indep : LinearIndepOn k v (labels s.chosen)
  kernel : ∀ x, (s.reduce.run x).get = 0 ↔ x ∈ Submodule.span k (v '' labels s.chosen)

omit [DecidableEq k] in
private theorem start_valid : Valid v start := by
  constructor <;> simp [start]
  intro x
  rw [show (Vector.ofFn x).get = x by funext i; simp [Vector.get]; rfl]

omit [DecidableEq k] in
private theorem pivot_valid {s : State k E r} (h : Valid v s) (e : E) (i : Fin r)
    (hi : (s.reduce.run (v e)).get i ≠ 0) :
    Valid v ⟨e :: s.chosen, extend s.reduce (s.reduce.run (v e)) i⟩ := by
  have hn : v e ∉ Submodule.span k (v '' labels s.chosen) :=
    fun he => hi (congrFun ((h.kernel _).mpr he) i)
  have he : e ∉ labels s.chosen :=
    fun he => hn (Submodule.subset_span (mem_image_of_mem _ he))
  constructor
  · exact List.nodup_cons.mpr ⟨he,h.nodup⟩
  · rw [labels_cons,linearIndepOn_insert he]
    exact ⟨h.indep,hn⟩
  · intro x
    let b := s.reduce.run (v e)
    have step_eq : ((extend s.reduce b i).run x).get =
        eliminate b.get i (s.reduce.run x).get := by
      funext j
      simp [PivotScan.vectorExtend,extend,Vector.get,eliminate]
      rfl
    obtain ⟨f,hf⟩ := s.reduce.linear
    rw [step_eq,eliminate_eq_zero _ _ hi,labels_cons,Set.image_insert_eq,
      Submodule.mem_span_insert]
    have hk (z : V) : f z = 0 ↔ z ∈ Submodule.span k (v '' labels s.chosen) := by rw [← hf,h.kernel]
    simp only [hf]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,x - a • v e,(hk _).mp (by rw [map_sub,map_smul,ha,sub_self]),
        by abel⟩
    · rintro ⟨a,y,hy,rfl⟩
      exact ⟨a,by rw [map_add,map_smul,(hk _).mpr hy,add_zero]⟩

private theorem step_spec {s : State k E r} (h : Valid v s) (e : E) :
    Valid v (step v s e) ∧
    (LinearIndepOn k v (insert e (labels s.chosen)) →
      labels (step v s e).chosen = insert e (labels s.chosen)) ∧
    (¬ LinearIndepOn k v (insert e (labels s.chosen)) →
      labels (step v s e).chosen = labels s.chosen) := by
  simp only [step]
  split
  next hn =>
    have hz : (s.reduce.run (v e)).get = 0 := by
      funext i
      simpa using List.find?_eq_none.mp hn i (List.mem_finRange i)
    refine ⟨h,fun hi => ?_,fun _ => rfl⟩
    have he := (linearIndepOn_insert_iff.mp hi).2 ((h.kernel _).mp hz)
    exact (insert_eq_of_mem he).symm
  next i hi =>
    have hp := pivot_valid v h e i (by simpa using List.find?_some hi)
    refine ⟨hp,fun _ => labels_cons _ _,fun hn => False.elim (hn ?_)⟩
    rw [← labels_cons]
    exact hp.indep

private theorem scan_valid {s : State k E r} (h : Valid v s) (xs : List E) :
    Valid v (xs.foldl (step v) s) := by
  induction xs generalizing s with
  | nil => exact h
  | cons e xs ih => exact ih (step_spec v h e).1

private theorem scan_of_indep {s : State k E r} (h : Valid v s) (xs : List E)
    (hi : LinearIndepOn k v (labels s.chosen ∪ labels xs)) :
    labels (xs.foldl (step v) s).chosen = labels s.chosen ∪ labels xs := by
  induction xs generalizing s with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨hv,ha,_⟩ := step_spec v h e
    rw [labels_cons, union_insert] at hi ⊢
    have hb := ha (hi.mono (insert_subset_insert subset_union_left))
    have he : labels (step v s e).chosen ∪ labels xs = insert e (labels s.chosen ∪ labels xs) := by
      rw [hb,insert_union]
    rw [List.foldl_cons,ih hv (he.symm ▸ hi),he]

theorem orderedBasis_nodup (xs : List E) : (orderedBasis v xs).Nodup := by
  simpa [orderedBasis] using (scan_valid v (start_valid v) xs).nodup

theorem orderedBasis_indep (xs : List E) :
    LinearIndepOn k v (labels (orderedBasis v xs)) := by
  rw [show labels (orderedBasis v xs) = labels (xs.foldl (step v) start).chosen by
    ext; simp [orderedBasis]]
  exact (scan_valid v (start_valid v) xs).indep

private theorem scan_span {s : State k E r} (h : Valid v s) (xs : List E) :
    let ys := (xs.foldl (step v) s).chosen
    labels ys ⊆ labels s.chosen ∪ labels xs ∧
    Submodule.span k (v '' labels ys) = Submodule.span k (v '' (labels s.chosen ∪ labels xs)) := by
  induction xs generalizing s with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨hs,ha,hn⟩ := step_spec v h e
    obtain ⟨hsub,hspan⟩ := ih hs
    dsimp only [List.foldl_cons] at hsub hspan ⊢
    rw [labels_cons,union_insert,hspan]
    by_cases hi : LinearIndepOn k v (insert e (labels s.chosen))
    · rw [ha hi,insert_union] at hsub ⊢
      exact ⟨hsub,rfl⟩
    · have he : v e ∈ Submodule.span k (v '' labels s.chosen) := by
        by_contra he
        exact hi (linearIndepOn_insert_iff.mpr ⟨h.indep,fun h' => (he h').elim⟩)
      rw [hn hi] at hsub ⊢
      refine ⟨hsub.trans (subset_insert _ _),?_⟩
      rw [Set.image_insert_eq,Submodule.span_insert_eq_span
        (Submodule.span_mono (image_mono subset_union_left) he)]

/-- The output spans exactly the input columns, with no ambient rank
assumption. This also handles a dependent block used to seed a scan. -/
theorem orderedBasis_span (xs : List E) :
    labels (orderedBasis v xs) ⊆ labels xs ∧
    Submodule.span k (v '' labels (orderedBasis v xs)) = Submodule.span k (v '' labels xs) := by
  rw [show labels (orderedBasis v xs) = labels (xs.foldl (step v) start).chosen by
    ext; simp [orderedBasis]]
  simpa only [start,labels_nil,empty_union] using scan_span v (start_valid v) xs

theorem independent_iff [DecidableEq E] (xs : List E) :
    independent v xs = true ↔ LinearIndepOn k v (labels xs) := by
  simp only [independent,List.all_eq_true,decide_eq_true_eq]
  refine ⟨fun h => (orderedBasis_indep v xs).mono (fun {_} he => h _ he),fun h => ?_⟩
  have he := scan_of_indep v (start_valid v) xs (by simpa [start] using h)
  rw [show labels (start (k := k) (E := E) (r := r)).chosen = ∅ from labels_nil,empty_union] at he
  intro e he'
  exact List.mem_reverse.mpr (show e ∈ labels (xs.foldl (step v) start).chosen from he.symm ▸ he')

/-- The function model of a production state. Pivot history additionally
records the row for each accepted label. -/
private def Agrees (s : State k E r) (t : PivotScan.State k E r) : Prop :=
  t.pivots.map Prod.fst = s.chosen ∧ t.reduce = fun y => (s.reduce.run y).get

private theorem step_agrees {s : State k E r} {t : PivotScan.State k E r}
    (h : Agrees s t) (e : E) :
    Agrees (step v s e) (PivotScan.step (· / ·) v .projected t e) := by
  unfold PivotScan.step step
  rw [h.2]
  dsimp only
  split
  · rename_i hi
    rw [hi]
    exact h
  · rename_i i hi
    rw [hi]
    refine ⟨by simp only [List.map_cons, h.1], ?_⟩
    rfl

private theorem fold_agrees {s : State k E r} {t : PivotScan.State k E r}
    (h : Agrees s t) (xs : List E) :
    Agrees (xs.foldl (step v) s) (xs.foldl (PivotScan.step (· / ·) v .projected) t) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons e xs ih => exact ih (step_agrees v h e)

/-- Erasing the observed pivot rows yields exactly the production result,
including scan order and any rejected repetitions. -/
theorem trace_labels (m : PivotScan.Mode) (xs : List E) :
    (PivotScan.trace (· / ·) v m xs).map Prod.fst = orderedBasis v xs := by
  rw [PivotScan.trace_eq, ← PivotScan.trace_eq _ _ .projected, PivotScan.trace,
    List.map_reverse, orderedBasis]
  exact congrArg List.reverse (fold_agrees (s := start)
    (t := ⟨[], PivotScan.initial .projected⟩) v ⟨rfl,rfl⟩ xs).1

/-- The observed residual vanishes exactly on the span of the input.
This permits augmenting the scan with additional outputs without
exposing the private production state. -/
theorem projected_kernel (xs : List E) (x : V) :
    (xs.foldl (PivotScan.step (· / ·) v .projected)
      ⟨[],PivotScan.initial .projected⟩).reduce x = 0 ↔
      x ∈ Submodule.span k (v '' labels xs) := by
  have h := fold_agrees (s := start) (t := ⟨[], PivotScan.initial .projected⟩) v ⟨rfl,rfl⟩ xs
  rw [h.2,(scan_valid v (start_valid v) xs).kernel,(scan_span v (start_valid v) xs).2]
  simp [start]

theorem trace_decision [DecidableEq E] (m : PivotScan.Mode) (xs : List E) :
    xs.all (fun e => decide (e ∈ (PivotScan.trace (· / ·) v m xs).map Prod.fst)) =
      independent v xs := by
  rw [trace_labels, independent]

/-- Reference elimination by composition of linear maps. -/
private structure LinearState (k E : Type*) [Field k] (r : ℕ) where
  pivots : List (E × Fin r)
  reduce : (Fin r → k) →ₗ[k] (Fin r → k)

private def linearStep (s : LinearState k E r) (e : E) : LinearState k E r :=
  let b := s.reduce (v e)
  match (List.finRange r).find? (fun i => decide (b i ≠ 0)) with
  | none => s
  | some i => ⟨(e,i) :: s.pivots, (eliminate b i).comp s.reduce⟩

/-- Full accepted pivot trace of the linear reference scan. -/
def linearTrace (xs : List E) : List (E × Fin r) :=
  (xs.foldl (linearStep v) ⟨[],LinearMap.id⟩).pivots.reverse

private def observe (s : LinearState k E r) : PivotScan.State k E r :=
  ⟨s.pivots, s.reduce⟩

private theorem observe_step (s : LinearState k E r) (e : E) :
    observe (linearStep v s e) = PivotScan.step (· / ·) v .composed (observe s) e := by
  unfold linearStep PivotScan.step
  dsimp only [observe]
  split <;> (rename_i h; rw [h])
  rfl

theorem trace_linear (m : PivotScan.Mode) (xs : List E) :
    PivotScan.trace (· / ·) v m xs = linearTrace v xs := by
  have h (s : LinearState k E r) (ys : List E) :
      ys.foldl (PivotScan.step (· / ·) v .composed) (observe s) =
        observe (ys.foldl (linearStep v) s) := by
    induction ys generalizing s with
    | nil => rfl
    | cons e ys ih => rw [List.foldl_cons, ← observe_step, ih, List.foldl_cons]
  rw [PivotScan.trace_eq, PivotScan.trace]
  exact congrArg (fun t => t.pivots.reverse) (h ⟨[],LinearMap.id⟩ xs)

open FieldPlucker
variable [Finite E] (hv : ∃ b, minor v b ≠ 0)

theorem independent_iff_column [DecidableEq E] (xs : List E) :
    independent v xs = true ↔ (columnMatroid v hv).Indep (labels xs) := by
  rw [independent_iff,column_indep]

variable [DecidablePred (columnMatroid v hv).Indep]

private theorem scan_eq {s : State k E r} (h : Valid v s) (xs : List E) :
    labels (xs.foldl (step v) s).chosen =
      greedyScan (columnMatroid v hv) (labels s.chosen) xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨hs,ha,hn⟩ := step_spec v h e
    rw [List.foldl_cons,ih hs]
    unfold greedyScan
    rw [List.foldl_cons]
    split
    next he => rw [ha ((column_indep v hv _).mp he)]
    next he => rw [hn (mt (column_indep v hv _).mpr he)]

/-- The input prefix fixes a prescribed independent set. Its order affects
the pivot sequence but leaves the mathematical starting set unchanged. -/
theorem orderedBasis_append (seed xs : List E) (hi : (columnMatroid v hv).Indep (labels seed)) :
    labels (orderedBasis v (seed ++ xs)) =
      greedyScan (columnMatroid v hv) (labels seed) xs := by
  have he := scan_of_indep v (start_valid v) seed
    (by simpa [start] using (column_indep v hv _).mp hi)
  rw [show labels (start (k := k) (E := E) (r := r)).chosen = ∅ from labels_nil,empty_union] at he
  rw [show labels (orderedBasis v (seed ++ xs)) =
    labels (xs.foldl (step v) (seed.foldl (step v) start)).chosen by
      ext; simp [orderedBasis,List.foldl_append],
    scan_eq v hv (scan_valid v (start_valid v) seed),he]

end Applications.Matroid.ColumnReduction
