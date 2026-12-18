import Applications.Matroid.FourElementNull
import Applications.Matroid.SixColumns
import Applications.Matroid.SixObstruction
import Examples.MatroidWeakIdyll

/-! # Realizability of one support over short-generated fields -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidSixSupport
open Applications.Matroid FieldPlucker Coefficients ShortNull SixRelations MatroidWeakIdyll
variable {K : Type*} [Field K]

example : Generated ((1 : ℚ) ::ₘ 2 ::ₘ -1 ::ₘ -2 ::ₘ 0) := by
  rw [generated_four_iff (by decide) (by decide) (by decide) (by decide)]
  norm_num

theorem necessary {r : ℕ} (P : StrongCoefficientMatroid (ShortNull K) (Fin 6) r)
    (hp : P.native = M) : (2 : K) = 0 := by
  have hr := KrasnerRecovery.native_rank (StrongCoefficientMatroid.map (Krasner.support _) P)
  rw [StrongCoefficientMatroid.native_map,hp,rank] at hr
  subst r
  induction P using Quotient.inductionOn with
  | _ p =>
    change (StrongCoefficientMatroid.mk p.val p.property).native = M at hp
    have hz (i j k : Fin 6) : minor3 (p.val.map (forget K)) i j k = 0 ↔
        minor MatroidShortNull.columns ![i,j,k] = 0 := by
      have he := congrArg (fun N : _root_.Matroid (Fin 6) ↦ N.IsBase (Set.range ![i,j,k])) hp
      simp only [M,strong,StrongCoefficientMatroid.native_mk,PluckerCoordinates.native_isBase,
        PluckerCoordinates.isBase_range,MatroidShortNull.point,forget_restrict,
        maximalMinors_apply] at he
      rw [minor3,PluckerCoordinates.map_apply,(forget K).map_eq_zero_iff]
      exact not_iff_not.mp (Iff.of_eq he)
    apply two_eq_zero p.val p.property
    simp only [mul_ne_zero_iff,ne_eq,hz]
    decide +kernel

theorem rational :
    (∃ P : StrongCoefficientMatroid ℚ (Fin 6) 3, P.native = M) ∧
    (∃ P : WeakCoefficientMatroid (ShortNull ℚ) (Fin 6) 3, P.native = M) ∧
    (∀ r, ¬ ∃ P : StrongCoefficientMatroid (ShortNull ℚ) (Fin 6) r, P.native = M) := by
  refine ⟨⟨strong,rfl⟩,⟨lifted,support⟩,?_⟩
  rintro r ⟨P,hp⟩
  exact two_ne_zero (necessary P hp)

theorem four_elements [CharP K 2] (hc : Nat.card K = 4) :
    ∃ P : StrongCoefficientMatroid (ShortNull K) (Fin 6) 3, P.native = M := by
  classical
  let _ : Finite K := Nat.finite_of_card_ne_zero (by rw [hc]; decide)
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨b,h0,h1⟩ : ∃ b : K, b ≠ 0 ∧ b ≠ 1 := by
    by_contra! hn
    have hs : Finset.univ ⊆ ({0,1} : Finset K) := by
      intro x _
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (hn x)
    have h := Finset.card_le_card hs
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,hc] at h
    simp at h
  have h2 : b ≠ 2 := by simpa [show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2] using h0
  refine ⟨StrongCoefficientMatroid.map (ofCardFour hc) (realization b),?_⟩
  rw [StrongCoefficientMatroid.native_map,same_support b h0 h1 h2 (-1 : ℚ)
    (by decide) (by decide) (by decide)]
  have he : columns (-1 : ℚ) = MatroidShortNull.columns := by
    simp [columns,MatroidShortNull.columns]
  unfold realization
  simp only [he,M,strong,MatroidShortNull.point,forget_restrict]

theorem characteristic_two :
    ∃ P : StrongCoefficientMatroid (ShortNull (GaloisField 2 2)) (Fin 6) 3, P.native = M :=
  four_elements (GaloisField.card 2 2 (by decide))

end Examples.MatroidSixSupport
