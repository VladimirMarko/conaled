import Applications.Matroid.Bicycle
import Examples.MatroidFieldDuality

/-! # Binary bicycles on parallel labels and a triangle with a loop -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidBicycle
open Applications.Matroid Binary FieldPlucker MatroidFieldDuality

theorem empty_odd (P : StrongCoefficientMatroid (ZMod 2) (Fin 0) 0) :
    Odd (Nat.card {B // P.native.IsBase B}) := by
  apply (bicycleSpace_eq_bot_iff_odd P.native_ground (native_even P)).mp
  apply eq_bot_iff.mpr
  intro x _
  exact show x = 0 from funext fun i ↦ Fin.elim0 i

theorem line_bicycle : bicycleSpace line.native = rowSpace copies ∧
    bicycleSpace line.native ≠ ⊥ := by
  rw [bicycleSpace,circuitSpan_native_dual,circuitSpan_native,line,
    toSubspace_mk,coordinateSubspace_minors,RankSubspace.dual_rowSubspace]
  change dependencySpace copies ⊓ rowSpace copies = rowSpace copies ∧
    dependencySpace copies ⊓ rowSpace copies ≠ ⊥
  rw [← self_annihilating.2,inf_idem]
  exact ⟨rfl,self_annihilating.1⟩

theorem line_even : Even (Nat.card {B // line.native.IsBase B}) := by
  rw [← Nat.not_odd_iff_even,← bicycleSpace_eq_bot_iff_odd line.native_ground (native_even line)]
  exact line_bicycle.2

theorem line_annihilator :
    (circuitSpan line.native).orthogonalBilin (dotProductBilin (ZMod 2) (ZMod 2)) =
      circuitSpan line.native := by
  rw [← circuitSpan_dual line.native_ground (native_even line),
    circuitSpan_native_dual,circuitSpan_native,line,toSubspace_mk,coordinateSubspace_minors,
    RankSubspace.dual_rowSubspace]
  exact self_annihilating.2

def triangle : Fin 4 → Fin 2 → ZMod 2 := ![![1,0],![0,1],![1,1],![0,0]]

theorem full : ∃ f, minor triangle f ≠ 0 := by
  refine ⟨![0,1],?_⟩
  change (Matrix.of (fun i j : Fin 2 ↦ triangle (![0,1] i) j)).det ≠ 0
  rw [Matrix.det_fin_two]
  decide

def system : StrongCoefficientMatroid (ZMod 2) (Fin 4) 2 :=
  StrongCoefficientMatroid.mk (maximalMinors triangle full) (maximalMinors_strong triangle full)

theorem loop : system.native.IsLoop 3 :=
  (column_loop triangle full _).mpr (by funext i; fin_cases i <;> rfl)

theorem triangle_odd : Odd (Nat.card {B // system.native.IsBase B}) := by
  change Odd (Nat.card {B // (columnMatroid triangle full).IsBase B})
  rw [← Nat.not_even_iff_odd,← ZMod.natCast_eq_zero_iff_even,← det_rowGram_eq_card,
    Matrix.det_fin_two]
  simp [rowGram,Matrix.mul_apply,Fin.sum_univ_succ,triangle]
  decide

theorem triangle_unique (x : Fin 4 → ZMod 2) :
    ∃! p : circuitSpan system.native × circuitSpan system.native✶, (p.1 : Fin 4 → ZMod 2) + p.2 = x :=
  (bicycleSpace_eq_bot_iff_unique system.native_ground (native_even system)).mp
    ((bicycleSpace_eq_bot_iff_odd system.native_ground (native_even system)).mpr triangle_odd) x

end Examples.MatroidBicycle
