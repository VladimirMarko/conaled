import Applications.Matroid.DualSupport
import Examples.MatroidPositive

/-! # Boundary ranks, exchanged loops and a self-dual binary line -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFieldDuality
open Applications.Matroid FieldPlucker MatroidPositive
variable {k E : Type*} [Field k] [Fintype E]

theorem zero_rank (P : StrongCoefficientMatroid k E 0) :
    (toSubspace (dual P)).val = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [(toSubspace (dual P)).property,Module.finrank_pi,Nat.sub_zero]

theorem full_rank (P : StrongCoefficientMatroid k E (Fintype.card E)) :
    (toSubspace (dual P)).val = ⊥ := by
  rw [← Submodule.finrank_eq_zero,(toSubspace (dual P)).property,Nat.sub_self]

theorem empty_ground (P : StrongCoefficientMatroid k (Fin 0) 0) :
    StrongCoefficientMatroid.castRank (by simp : Fintype.card (Fin 0) - 0 = 0) (dual P) = P :=
  Subsingleton.elim _ _

def system : StrongCoefficientMatroid ℚ (Fin 4) 2 :=
  StrongCoefficientMatroid.mk (maximalMinors columns full) (maximalMinors_strong columns full)

theorem exchanged :
    (dual system).native.IsLoop 3 ∧ (dual system).native.IsColoop 0 ∧
      (toSubspace (dual system)).val = dependencySpace columns := by
  rw [native_dual]
  exact ⟨coloop.dual_isLoop,loop.dual_isColoop,dual_minors columns full⟩

theorem twice :
    StrongCoefficientMatroid.castRank (Nat.sub_sub_self (toSubspace system).rank_le_card)
      (dual (dual system)) = system :=
  FieldPlucker.dual_dual system

def copies : Bool → Fin 1 → ZMod 2 := fun _ _ ↦ 1

theorem spanning : ∃ x, minor copies x ≠ 0 := by
  refine ⟨fun _ ↦ true,?_⟩
  change (Matrix.of (fun _ _ : Fin 1 ↦ (1 : ZMod 2))).det ≠ 0
  rw [Matrix.det_fin_one]
  exact one_ne_zero

/-- In characteristic two this nonzero line is its own annihilator. -/
theorem self_annihilating :
    rowSpace copies ≠ ⊥ ∧ rowSpace copies = dependencySpace copies := by
  constructor
  · rw [ne_eq,← Submodule.finrank_eq_zero,rowSpace_finrank copies spanning]
    decide
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,mem_dependencySpace]
    intro j
    simp [copies]
    decide
  rw [dependencySpace_finrank copies spanning,rowSpace_finrank copies spanning,Fintype.card_bool]

def line : StrongCoefficientMatroid (ZMod 2) Bool 1 :=
  StrongCoefficientMatroid.mk (maximalMinors copies spanning) (maximalMinors_strong copies spanning)

theorem self_dual :
    StrongCoefficientMatroid.castRank (by simp : Fintype.card Bool - 1 = 1) (dual line) = line := by
  apply (subspaceEquiv (k := ZMod 2) (E := Bool) (r := 1)).injective
  apply Subtype.ext
  change (toSubspace _).val = (toSubspace line).val
  refine (toSubspace_castRank_val (s := 1) _ (dual line)).trans ?_
  rw [line,dual_minors,toSubspace_mk,coordinateSubspace_minors]
  exact self_annihilating.2.symm

end Examples.MatroidFieldDuality
