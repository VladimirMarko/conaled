import Applications.Matroid.FieldMinors
import Applications.Matroid.CodeErasure
import Examples.MatroidErasure

/-! # Signed field minors and erasures with redundant checks -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidCodeMinors
open Applications.Matroid FieldPlucker ColumnReduction Module
open StrongCoefficientMatroid

def columns : Fin 3 → Fin 1 → ℚ := ![![1],![-1],![0]]

theorem full : ∃ b, minor columns b ≠ 0 := by
  refine ⟨![0],?_⟩
  unfold minor
  erw [Matrix.det_fin_one]
  exact one_ne_zero

def P := mk _ (maximalMinors_strong columns full)

theorem space : (toSubspace P).val = rowSpace columns := by
  rw [P,toSubspace_mk,coordinateSubspace_minors]
  rfl

theorem loop : P.native.IsLoop 2 := (column_loop columns full 2).mpr (by
  funext i
  fin_cases i
  rfl)

theorem coloop : P.dual.native.IsColoop 2 := by
  rw [StrongCoefficientMatroid.native_dual,_root_.Matroid.dual_isColoop_iff_isLoop]
  exact loop

abbrev S := remaining (2 : Fin 3)
def a : S := ⟨0,show (0 : Fin 3) ≠ 2 by decide⟩
def b : S := ⟨1,show (1 : Fin 3) ≠ 2 by decide⟩

theorem opposite (x : S → ℚ) (hx : x ∈ puncture (rowSpace columns) S) :
    x b = -x a := by
  rw [puncture_rowSpace,mem_rowSpace_iff_linear] at hx
  obtain ⟨L,hL⟩ := hx
  rw [← hL,← hL]
  have he : columns b = -columns a := by
    funext i
    fin_cases i
    norm_num [columns,a,b]
  exact (congrArg L he).trans (map_neg L _)

/-- Deleting the loop retains the relative minus sign. -/
theorem signed_delete :
    ∃ x ∈ (toSubspace (P.delete 2 loop.not_isColoop)).val, x a = 1 ∧ x b = -1 := by
  rw [toSubspace_delete,space]
  let x := fun i : S ↦ columns i 0
  have hx : x ∈ puncture (rowSpace columns) S := by
    rw [puncture_rowSpace]
    exact Submodule.subset_span (Set.mem_range_self (f := fun j (i : S) ↦ columns i j) 0)
  exact ⟨x,hx,rfl,opposite x hx⟩

theorem dual_contract :
    (toSubspace (P.dual.contract 2 coloop.isNonloop)).val =
      codeDual (puncture (rowSpace columns) S) := by
  erw [toSubspace_contract,tractDual_eq_dual,toSubspace_dual,codeDual_puncture,← space]
  rfl

theorem coloop_delete :
    (toSubspace (P.dual.deleteColoop 2 coloop)).val =
      puncture (toSubspace P.dual).val S :=
  toSubspace_deleteColoop _ _

theorem loop_contract :
    (toSubspace (P.contractLoop 2 loop)).val = shortened (rowSpace columns) S := by
  rw [toSubspace_contractLoop,space]

theorem redundant_defect :
    (labels [0,1,0] : Set (Fin 3)).ncard -
      finrank ℚ (Submodule.span ℚ (MatroidErasure.redundant '' labels [0,1,0])) = 1 := by
  rw [← Erasure.freeLabels_eq_defect _ (Equiv.refl _)]
  decide +kernel

/-- On the surviving parallel pair, shortening away the second
label kills the whole code, while puncturing leaves a nonzero word. -/
theorem parallel :
    shortened (puncture (rowSpace columns) S) (remaining b) = ⊥ ∧
      puncture (puncture (rowSpace columns) S) (remaining b) ≠ ⊥ := by
  constructor
  · apply eq_bot_iff.mpr
    intro x hx
    have h := opposite _ ((mem_shortened _ _).mp hx)
    rw [extendWord_zero _ _ (show b ∉ remaining b from fun h ↦ h rfl),eq_comm,neg_eq_zero] at h
    have ha : a ≠ b := by intro e; exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val e)
    rw [Submodule.mem_bot]
    funext i
    have hi : i.val = a := by
      apply Subtype.ext
      have hn : i.val.val ≠ 2 := i.val.property
      have hb : i.val.val ≠ 1 := fun he ↦ i.property (Subtype.ext he)
      change i.val.val = 0
      omega
    exact (extendWord_val _ x i).symm.trans (hi.symm ▸ h)
  obtain ⟨x,hx,ha,_⟩ := signed_delete
  rw [toSubspace_delete,space] at hx
  have hm := (mem_puncture _ (remaining b)).mpr ⟨x,hx,rfl⟩
  intro he
  rw [he,Submodule.mem_bot] at hm
  have hab : a ≠ b := fun e ↦ (by decide : (0 : Fin 3) ≠ 1) (congrArg Subtype.val e)
  exact one_ne_zero (ha.symm.trans (congrFun hm ⟨a,hab⟩))

theorem twice :
    puncture (puncture (rowSpace columns) S) (remaining b) =
      (puncture (rowSpace columns) (Subtype.val '' remaining b)).map
        (LinearEquiv.funCongrLeft ℚ ℚ (retained S (remaining b))).toLinearMap :=
  puncture_puncture _ _ _

theorem empty :
    shortened (rowSpace columns) ∅ = puncture (rowSpace columns) ∅ :=
  Subsingleton.elim _ _

end Examples.MatroidCodeMinors
