import Applications.Matroid.WeakFieldChart
import Applications.Matroid.Rescaling

/-! # Weak projective field matroids and subspace recovery -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FieldPlucker
open Coefficients
variable {k K E : Type*} [Field k] [Field K] {r : ℕ}

/-- Inverse to forgetting the strong relations, with no change of coordinates. -/
def weakStrongEquiv : WeakCoefficientMatroid k E r ≃ StrongCoefficientMatroid k E r :=
  (Equiv.ofBijective StrongCoefficientMatroid.toWeak
    ⟨StrongCoefficientMatroid.toWeak_injective, by
      intro M
      induction M using Quotient.inductionOn with
      | _ p => exact ⟨StrongCoefficientMatroid.mk p.val ((weak_iff_strong p.val).mp p.property),rfl⟩⟩).symm

@[simp] theorem toWeak_weakStrongEquiv (M : WeakCoefficientMatroid k E r) :
    (weakStrongEquiv M).toWeak = M := weakStrongEquiv.symm_apply_apply M

@[simp] theorem weakStrongEquiv_toWeak (M : StrongCoefficientMatroid k E r) :
    weakStrongEquiv M.toWeak = M := weakStrongEquiv.apply_symm_apply M

@[simp] theorem weakStrongEquiv_mk (p : PluckerCoordinates k E r) (hp : p.Weak) :
    weakStrongEquiv (WeakCoefficientMatroid.mk p hp) =
      StrongCoefficientMatroid.mk p ((weak_iff_strong p).mp hp) := by
  apply StrongCoefficientMatroid.toWeak_injective
  rw [toWeak_weakStrongEquiv]
  rfl

theorem weakStrongEquiv_map (f : Hom k K) (M : WeakCoefficientMatroid k E r) :
    weakStrongEquiv (WeakCoefficientMatroid.map f M) =
      StrongCoefficientMatroid.map f (weakStrongEquiv M) := by
  apply StrongCoefficientMatroid.toWeak_injective
  simp

theorem weakStrongEquiv_smul (t : E → kˣ) (M : WeakCoefficientMatroid k E r) :
    weakStrongEquiv (t • M) = t • weakStrongEquiv M := by
  apply StrongCoefficientMatroid.toWeak_injective
  simp

@[simp] theorem native_weakStrongEquiv [Finite E] (M : WeakCoefficientMatroid k E r) :
    (weakStrongEquiv M).native = M.native := by
  rw [← StrongCoefficientMatroid.native_toWeak, toWeak_weakStrongEquiv]

variable [Fintype E]

/-- The existing subspace equivalence, now applicable to weak projective data. -/
def weakSubspaceEquiv : WeakCoefficientMatroid k E r ≃ RankSubspace k E r :=
  weakStrongEquiv.trans subspaceEquiv

theorem weakSubspaceEquiv_map (f : Hom k K) (M : WeakCoefficientMatroid k E r) :
    weakSubspaceEquiv (WeakCoefficientMatroid.map f M) =
      scalarExtend f.toRingHom (weakSubspaceEquiv M) := by
  rw [weakSubspaceEquiv, Equiv.trans_apply, weakStrongEquiv_map]
  exact toSubspace_map_hom f _

theorem weakSubspaceEquiv_mk (p : PluckerCoordinates k E r) (hp : p.Weak)
    {b : Fin r → E} (hb : p b ≠ 0) :
    weakSubspaceEquiv (WeakCoefficientMatroid.mk p hp) =
      rowSubspace (replacementChart p b) (replacement_full p hb) := by
  rw [weakSubspaceEquiv, Equiv.trans_apply, weakStrongEquiv_mk, ← coordinateSubspace_minors]
  exact coordinateSubspace_scalarEquivalent _ _ ⟨_, replacement_eq p hp hb⟩

end Applications.Matroid.FieldPlucker
