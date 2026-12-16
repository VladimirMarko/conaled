import Applications.Matroid.TractDuality

/-! # Duality, scales and change of coefficients on two labels -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidTractDuality
open Applications.Matroid PluckerCoordinates Coefficients

def line : PluckerCoordinates ℚ (Fin 2) 1 :=
  rankOne (fun _ => 1) ⟨0,one_ne_zero⟩

theorem strong : line.Strong := rankOne_strong _ _

def point := StrongCoefficientMatroid.mk line strong

def weights : Fin 2 → ℚˣ := ![Units.mk0 2 (by decide),1]

theorem global_sign :
    (StrongCoefficientMatroid.mk (line.scale (-1)) (strong.scale (-1))).dual = point.dual := by
  apply congrArg StrongCoefficientMatroid.dual
  exact StrongCoefficientMatroid.mk_eq_mk.mpr ⟨-1,rfl⟩

theorem inverse_weights :
    (weights • point).dual = weights⁻¹ • point.dual :=
  point.dual_smul weights

theorem weight_detected : weights • point ≠ point := by
  intro h
  obtain ⟨u,hu⟩ := StrongCoefficientMatroid.mk_eq_mk.mp h
  have e (i : Fin 2) := congrArg (fun p : PluckerCoordinates ℚ (Fin 2) 1 => p ![i]) hu
  have h₀ := e 0
  have h₁ := e 1
  norm_num [line,rankOne,weights] at h₀ h₁
  exact absurd (h₀.trans h₁.symm) (by decide)

theorem wrong_weights : (weights • point).dual ≠ weights • point.dual := by
  intro h
  have he : (weights • point).dual = (weights⁻¹ • point).dual := by
    rw [h, StrongCoefficientMatroid.dual_smul, inv_inv]
  obtain ⟨u,hu⟩ := StrongCoefficientMatroid.mk_eq_mk.mp
    (StrongCoefficientMatroid.dual_injective he)
  have e (i : Fin 2) := congrArg (fun p : PluckerCoordinates ℚ (Fin 2) 1 => p ![i]) hu
  have h₀ := e 0
  have h₁ := e 1
  norm_num [line,rankOne,weights] at h₀ h₁
  norm_num [← h₁] at h₀

theorem forget_weights :
    (StrongCoefficientMatroid.map (Krasner.support ℚ) (weights • point)).dual =
      StrongCoefficientMatroid.map (Krasner.support ℚ) point.dual := by
  rw [StrongCoefficientMatroid.map_smul,
    show (fun i => Units.map (Krasner.support ℚ).toMonoidWithZeroHom.toMonoidHom
      (weights i)) = (1 : Fin 2 → Krasnerˣ) by
        funext i
        apply Units.ext
        simp [Krasner.supportMap],
    one_smul,StrongCoefficientMatroid.dual_map]

theorem swap_labels :
    (StrongCoefficientMatroid.relabel (Equiv.swap 0 1) (weights • point)).dual =
      StrongCoefficientMatroid.relabel (Equiv.swap 0 1) (weights⁻¹ • point.dual) := by
  rw [← inverse_weights]
  exact StrongCoefficientMatroid.dual_relabel (Equiv.swap (0 : Fin 2) 1) (weights • point)

theorem empty_and_full (n : ℕ) :
    let z := StrongCoefficientMatroid.mk (rankZero (F := ℚ) (E := Fin n)) rankZero_strong
    StrongCoefficientMatroid.castRank (by simp) z.dual.dual = z := by
  intro z
  exact z.dual_dual

theorem empty_ground :
    let z := StrongCoefficientMatroid.mk (rankZero (F := ℚ) (E := Fin 0)) rankZero_strong
    StrongCoefficientMatroid.castRank (by simp) z.dual = z := by
  intro z
  exact Subsingleton.elim _ _

end Examples.MatroidTractDuality
