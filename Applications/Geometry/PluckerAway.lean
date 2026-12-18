import Applications.Geometry.PluckerQuadric

/-! Dehomogenization on a standard open of the integral Plücker quadric. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Applications.Matroid.PluckerCharts.Ordinary
open IntegralChart

abbrev PatchRing (j : Coordinate) := Away grading (variableClass j)
abbrev Local (j : Coordinate) := Localization.Away (variableClass j)
abbrev loc (j : Coordinate) := algebraMap ConeRing (Local j)
abbrev valMap (j : Coordinate) := algebraMap (PatchRing j) (Local j)

variable (j : Coordinate)

def ratio (i : Coordinate) : PatchRing j :=
  Away.isLocalizationElem (degree j) (degree i)

theorem ratio_mul (i : Coordinate) :
    valMap j (ratio j i) * loc j (variableClass j) = loc j (variableClass i) := by
  unfold ratio Away.isLocalizationElem
  unfold valMap Local PatchRing
  rw [HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  simpa only [pow_one] using IsLocalization.mk'_spec (Local j) (variableClass i)
    (⟨variableClass j, 1, pow_one _⟩ : Submonoid.powers (variableClass j))

lemma unit : IsUnit (loc j (variableClass j)) := IsLocalization.Away.algebraMap_isUnit _

def normalized : Chart j (PatchRing j) := by
  refine ⟨ratio j, ?_, (null_quadric_iff _).mpr ?_⟩
  · apply val_injective (𝒜 := grading) (Submonoid.powers (variableClass j))
    apply (unit j).mul_right_cancel
    change valMap j (ratio j j) * _ = valMap j 1 * _
    rw [ratio_mul, map_one, one_mul]
  · apply val_injective (𝒜 := grading) (Submonoid.powers (variableClass j))
    apply ((unit j).pow 2).mul_right_cancel
    rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply,
      map_add, map_sub, map_mul, map_mul,
      map_mul, map_zero, zero_mul]
    have e := congrArg (loc j) relation
    rw [map_add, map_sub, map_mul, map_mul, map_mul, map_zero] at e
    rw [← ratio_mul j .p12, ← ratio_mul j .p34, ← ratio_mul j .p13, ← ratio_mul j .p24,
      ← ratio_mul j .p14, ← ratio_mul j .p23] at e
    convert e using 1
    ring

def chartMap : Carrier j →+* PatchRing j := evaluate (normalized j)

theorem chartMap_coord (i : Coordinate) : chartMap j (IntegralChart.coordinate j i) = ratio j i :=
  evaluate_coordinate _ _

def specialize : ConeRing →+* Carrier j :=
  Ideal.Quotient.lift quadricIdeal (Ideal.Quotient.mk (IntegralChart.relations j)) (by
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((Ideal.span_mono (show ({equation} : Set _) ⊆ {X j - 1, equation} by simp)) hx))

theorem specialize_coord (i : Coordinate) : specialize j (variableClass i) =
    IntegralChart.coordinate j i := rfl

/-- Evaluate a homogeneous fraction by setting the pivot equal to one. -/
def inverse : PatchRing j →+* Carrier j :=
  (IsLocalization.Away.lift (variableClass j)
    (show IsUnit (specialize j (variableClass j)) by
      rw [specialize_coord, IntegralChart.coordinate_self]
      exact isUnit_one)).comp
      (valMap j)

theorem inverse_ratio (i : Coordinate) : inverse j (ratio j i) = IntegralChart.coordinate j i := by
  let g := IsLocalization.Away.lift (S := Local j) (variableClass j)
    (show IsUnit (specialize j (variableClass j)) by
      rw [specialize_coord, IntegralChart.coordinate_self]; exact isUnit_one)
  have hg (i : Coordinate) : g (loc j (variableClass i)) = IntegralChart.coordinate j i :=
    IsLocalization.Away.lift_eq _ _ _
  have h := congrArg g (ratio_mul j i)
  rw [map_mul, hg, IntegralChart.coordinate_self, mul_one, hg] at h
  exact h

private lemma eval_scale {R : Type*} [CommRing R] (a b : MvPolynomial Coordinate ℤ →+* R)
    (s : R) (e : ∀ i, a (X i) * s = b (X i)) {p : MvPolynomial Coordinate ℤ} {n : ℕ}
    (hp : p.IsHomogeneous n) : a p * s ^ n = b p := by
  have h (f : MvPolynomial Coordinate ℤ →+* R) :
      f = eval₂Hom (Int.castRingHom R) (fun i => f (X i)) := by
    apply MvPolynomial.ringHom_ext
    · intro z; simp
    · intro i; simp
  rw [h a, h b]
  change eval₂ _ _ p * s ^ n = eval₂ _ _ p
  rw [eval₂_eq', eval₂_eq', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hn : d.degree = n := by
    simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using hp (mem_support_iff.mp hd)
  rw [← hn, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [← mul_pow, e]

/-- Clear the denominator of a degree-zero fraction by rescaling a homogeneous lift. -/
theorem surjective : Function.Surjective (chartMap j) := by
  intro z
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective grading (degree j) z
  obtain ⟨p, hp, rfl⟩ := (SquareKit.GradedQuotient.mem _ _).mp hx
  refine ⟨Ideal.Quotient.mk (IntegralChart.relations j) p, ?_⟩
  let a := (valMap j).comp ((chartMap j).comp (Ideal.Quotient.mk (IntegralChart.relations j)))
  let b := (loc j).comp (Ideal.Quotient.mk quadricIdeal)
  have eq (i : Coordinate) : a (X i) * loc j (variableClass j) = b (X i) := by
    change valMap j (chartMap j (IntegralChart.coordinate j i)) * _ = _
    rw [chartMap_coord, ratio_mul]
    rfl
  have e := eval_scale a b _ eq (show p.IsHomogeneous n by simpa using hp)
  apply val_injective (𝒜 := grading) (Submonoid.powers (variableClass j))
  apply ((unit j).pow n).mul_right_cancel
  rw [Away.val_mk, Localization.mk_eq_mk']
  refine e.trans ?_
  have r := IsLocalization.mk'_spec (Local j) (Ideal.Quotient.mk quadricIdeal p)
    (⟨variableClass j ^ n, n, rfl⟩ : Submonoid.powers (variableClass j))
  simp only [map_pow] at r
  exact r.symm

/-- The normalized integral chart is the degree-zero localization of the cone. -/
def chartEquiv : Carrier j ≃+* PatchRing j :=
  RingEquiv.ofBijective (chartMap j) ⟨by
    have e : (inverse j).comp (chartMap j) = RingHom.id _ := by
      apply IntegralChart.hom_ext
      intro i
      rw [RingHom.comp_apply, chartMap_coord, inverse_ratio]
      rfl
    intro x y h
    simpa only [← RingHom.comp_apply, e, RingHom.id_apply] using congrArg (inverse j) h,
    surjective j⟩

end Applications.Matroid.PluckerCharts.Ordinary
