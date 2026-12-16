import Applications.Matroid.CountingIntersections
import Examples.MatroidUniformObstruction
import Examples.MatroidWeakField

/-! # Four contributing labels, a parallel pair, a loop and a coloop -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidIntersections
open Applications.Matroid Applications.Matroid.Coefficients CountingTract Set
open MatroidUniformObstruction
local instance : Fact (2 ≤ 2+1) := ⟨by decide⟩

/-- The four terms from the failed relation are counted by a single
intersection in the six-label matroid. -/
theorem four_labels :
    let M := (obstruction 2).native six_labels.2.2.1
    ∃ C K, M.IsCircuit C ∧ M.IsCocircuit K ∧ (C ∩ K).ncard = 4 := by
  have hc := four_terms.1
  rw [PluckerCoordinates.term_count_eq _ _ _ Sum.inl_injective] at hc
  have hn := nonempty_of_ncard_ne_zero (show
      ((obstruction 2).termSupport Sum.inl Sum.inr).ncard ≠ 0 by omega)
  obtain ⟨C,K,hC,hK,he⟩ := PluckerCoordinates.termSupport_intersection
    ((obstruction 2).native_isBase six_labels.2.2.1) Sum.inl_injective hn
  exact ⟨C,K,hC,hK,he ▸ hc⟩

theorem obstruction_by_intersection : ¬ (obstruction 2).Strong := by
  obtain ⟨C,K,hc,hk,he⟩ := four_labels
  intro h
  have := (strong_iff_intersections six_labels.2.2.1).mp h C K hc hk
  omega

def parallel : PluckerCoordinates (Carrier (2+1)) (Fin 3) 1 :=
  PluckerCoordinates.rankOne (fun i ↦ if i = 2 then 0 else 1) ⟨0,by simp⟩

theorem parallel_strong : parallel.Strong := parallel.strong_of_rank_le_one le_rfl

theorem loop : (parallel.native parallel_strong.weak).IsLoop 2 := by
  unfold parallel
  rw [PluckerCoordinates.rankOne_native_isLoop]
  simp

theorem parallel_intersections :
    let M := parallel.native parallel_strong.weak
    ∀ C K, M.IsCircuit C → M.IsCocircuit K → (C ∩ K).ncard ≤ 3 :=
  (strong_iff_intersections parallel_strong.weak).mp parallel_strong

theorem parallel_pair :
    let M := parallel.native parallel_strong.weak
    ∃ C K, M.IsCircuit C ∧ M.IsCocircuit K ∧ C ∩ K = {0,1} := by
  let x : Fin 2 → Fin 3 := ![0,1]
  have hx : Function.Injective x := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x]
  have he : parallel.termSupport x Fin.elim0 = {0,1} := by
    ext z
    rw [PluckerCoordinates.termSupport]
    constructor
    · rintro ⟨i,_,rfl⟩
      fin_cases i <;> simp [x]
    rintro (rfl | h)
    · exact ⟨0,by simp [PluckerCoordinates.relationTerms,parallel,
        PluckerCoordinates.rankOne,x],rfl⟩
    have : z = 1 := h
    subst z
    exact ⟨1,by simp [PluckerCoordinates.relationTerms,parallel,
      PluckerCoordinates.rankOne,x],rfl⟩
  obtain ⟨C,K,hC,hK,hCK⟩ := PluckerCoordinates.termSupport_intersection
    (parallel.native_isBase parallel_strong.weak) hx
    (show (parallel.termSupport x Fin.elim0).Nonempty by rw [he]; simp)
  exact ⟨C,K,hC,hK,hCK.symm.trans he⟩

theorem coloop :
    let p : PluckerCoordinates (Carrier (2+1)) Bool 1 :=
      PluckerCoordinates.rankOne (fun b ↦ if b then 1 else 0) ⟨true,by simp⟩
    (p.native (p.strong_of_rank_le_one le_rfl).weak).IsColoop true := by
  rw [_root_.Matroid.isColoop_iff_forall_mem_isBase]
  intro B hb
  rw [PluckerCoordinates.native_isBase,PluckerCoordinates.rankOne_isBase] at hb
  obtain ⟨b,hb,rfl⟩ := hb
  cases b <;> simp_all

theorem zero_rank {E : Type*} [Finite E] (p : PluckerCoordinates (Carrier (2+1)) E 0) :
    let M := p.native (p.strong_of_rank_le_one (by decide)).weak
    ∀ C K, M.IsCircuit C → M.IsCocircuit K → (C ∩ K).ncard ≤ 3 :=
  (strong_iff_intersections (p.strong_of_rank_le_one (by decide)).weak).mp
    (p.strong_of_rank_le_one (by decide))

theorem exact_pair :
    ∃ (x : Fin 2 → Fin 3) (y : Fin 0 → Fin 3), Function.Injective x ∧
      Function.Injective y ∧ range x \ range y = {0,1} ∧ parallel.termSupport x y = {0,1} := by
  obtain ⟨C,K,hc,hk,he⟩ := parallel_pair
  rw [← he]
  exact PluckerCoordinates.realize_intersection_exact
    (parallel.native_isBase parallel_strong.weak) hc hk (by rw [he]; simp)

theorem four_required : ¬ (obstruction 2).Bounded 4 := by
  obtain ⟨C,K,hc,hk,he⟩ := four_labels
  intro hp
  have h := (PluckerCoordinates.bounded_iff_intersections_of_count
    ((obstruction 2).native_isBase six_labels.2.2.1)
    (fun k ↦ k ≠ 1 ∧ k ≤ 3) null_iff 4).mp hp C K hc hk he.le
  omega

/-- Picking representatives independently from two parallel classes
leaves an extra label in the indexing difference. -/
theorem strict_gap :
    let x : Fin 3 → ℕ := ![0,2,1]
    let y : Fin 1 → ℕ := ![3]
    Function.Injective x ∧ Function.Injective y ∧
      0 ∈ MatroidWeakField.binary.termSupport x y ∧
      MatroidWeakField.binary.termSupport x y ⊂ range x \ range y := by
  intro x y
  refine ⟨?_,Function.injective_of_subsingleton _,⟨0,?_,rfl⟩,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [x]
  · simp [PluckerCoordinates.relationTerms,MatroidWeakField.binary,FieldPlucker.rankTwo,
      FieldPlucker.minorTwo,MatroidWeakField.columns,x,y,Fin.succAbove]
  · exact PluckerCoordinates.termSupport_subset_sdiff _ _ _
  intro h
  have h1 : 1 ∈ range x \ range y := by
    refine ⟨⟨2,rfl⟩,?_⟩
    rintro ⟨i,hi⟩
    fin_cases i
    simp [y] at hi
  obtain ⟨i,hi,hi'⟩ := h h1
  fin_cases i
  · simp [x] at hi'
  · simp [x] at hi'
  · exact hi (by
      simp [PluckerCoordinates.relationTerms,MatroidWeakField.binary,FieldPlucker.rankTwo,
        FieldPlucker.minorTwo,MatroidWeakField.columns,x,y,Fin.succAbove])

end Examples.MatroidIntersections
