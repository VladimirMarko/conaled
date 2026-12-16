import Applications.Matroid.FieldCocircuits
import Examples.MatroidChirotope

/-! # Different hyperplane bases, reorientation, a coloop and empty rank -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidCocircuitVectors
open Applications.Matroid FieldPlucker PluckerCoordinates Coefficients.SignTract Function
open MatroidChirotope

def columns : Fin 4 → ℚ × ℚ := ![(1,0),(0,1),(-2,0),(0,3)]

def plane : PluckerCoordinates ℚ (Fin 4) 2 :=
  rankTwo columns ⟨0,1,by simp [minorTwo,columns]⟩

/-- Both the pivot and the complementary basis change. Normalization
at 0 gives the same vector, even though the value at 0 changes. -/
theorem two_bases :
    let x := fun f ↦ replacementChart plane ![0,1] f 0
    let y := fun f ↦ replacementChart plane ![3,2] f 1
    x 0 = 1 ∧ y 0 = -1/2 ∧ support x = support y ∧
      (∃ a : ℚˣ, x = fun f ↦ a.val * y f) ∧ ∀ f, x f / x 0 = y f / y 0 := by
  intro x y
  have hx : plane ![0,1] ≠ 0 := by simp [plane,rankTwo,columns,minorTwo]
  have hy : plane ![3,2] ≠ 0 := by norm_num [plane,rankTwo,columns,minorTwo]
  have h0 : x 0 = 1 := by
    exact (replacementChart_basis plane hx 0 0).trans (ite_eq_left rfl)
  have hs : support x = support y := by
    ext i
    fin_cases i <;> norm_num [mem_support,x,y,replacementChart,plane,rankTwo,minorTwo,columns,update]
  have hp : plane.Weak := (rankTwo_strong _ _).weak
  refine ⟨h0,?_,hs,cocircuit_proportional hp (replacement_mem hx 0) (replacement_mem hy 1) hs,
    cocircuit_ratio hp
    (replacement_mem hx 0) (replacement_mem hy 1) hs (by change x 0 ≠ 0; simp [h0])⟩
  norm_num [y,replacementChart,plane,rankTwo,minorTwo,columns,update]

theorem reorientation :
    columnMatroid line full = columnMatroid reoriented reoriented_full ∧
    ((maximalMinors line full).map (signMap ℚ)).cocircuitVectors ≠
      ((maximalMinors reoriented reoriented_full).map (signMap ℚ)).cocircuitVectors := by
  refine ⟨native_unchanged,fun h ↦ changed_signs.1 ?_⟩
  rw [projectiveChirotope,projectiveChirotope,StrongCoefficientMatroid.map_mk,
    StrongCoefficientMatroid.map_mk,StrongCoefficientMatroid.mk_eq_mk]
  exact (scalarEquivalent_iff_cocircuitVectors ((maximalMinors_strong _ _).map _).weak
    ((maximalMinors_strong _ _).map _).weak).mpr h

theorem signed_minimal (z : Fin 3 → SignType) :
    z ∈ ((maximalMinors line full).map (signMap ℚ)).cocircuitVectors ↔
      ∃ x, MinimalVector (rowSpace line) x ∧
        ∃ a : SignTypeˣ, z = fun f ↦ a.val * signMap ℚ (x f) := by
  rw [cocircuitVectors_map]
  simp_rw [mem_cocircuitVectors_iff_minimal_row]

theorem coloop :
    let p := rankOne (fun b : Bool ↦ if b then (1 : ℚ) else 0) ⟨true,by simp⟩
    (p.native (rankOne_strong _ _).weak).IsColoop true ∧
      {true} ∈ support '' p.cocircuitVectors := by
  intro p
  have h : (p.native (rankOne_strong _ _).weak).IsColoop true := by
    rw [_root_.Matroid.isColoop_iff_forall_mem_isBase]
    intro B hb
    rw [native_isBase,rankOne_isBase] at hb
    obtain ⟨b,hb,rfl⟩ := hb
    cases b <;> simp_all
  exact ⟨h,(cocircuitVectors_support (rankOne_strong _ _).weak _).mpr h.isCocircuit⟩

theorem rank_zero {F E : Type*} [CommGroupWithZero F] [Coefficients.NullRelation F]
    [Coefficients.Tract F] (p : PluckerCoordinates F E 0) : p.cocircuitVectors = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨_,_,i,_⟩
  exact Fin.elim0 i

end Examples.MatroidCocircuitVectors
