import Applications.Matroid.UniversalComparison
import Examples.MatroidUniversalIdyll
import Examples.MatroidShortNull

/-! # The comparison is invertible in rank two and can fail in rank three -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidWeakIdyll
open Applications.Matroid Coefficients PluckerBand WeakRealization MatroidShortNull

theorem four_point (i : Fin MatroidUniversalIdyll.M.eRank.toNat → Fin 4)
    (hi : i ∈ Realization.bases MatroidUniversalIdyll.M) :
    Invertible (MatroidRescaling.four 2).native_ground hi :=
  invertible_low _ _ MatroidUniversalIdyll.rank.le

def strong := StrongCoefficientMatroid.mk (point.map (ShortNull.forget ℚ)) image_strong
def lifted := WeakCoefficientMatroid.mk point weak
abbrev M := strong.native

theorem rank : M.eRank.toNat = 3 := by
  have h := KrasnerRecovery.native_rank (StrongCoefficientMatroid.map (Krasner.support ℚ) strong)
  rwa [StrongCoefficientMatroid.native_map] at h

theorem support : lifted.native = M := by
  rw [← WeakCoefficientMatroid.native_map (ShortNull.forget ℚ),← show strong.toWeak =
    WeakCoefficientMatroid.map (ShortNull.forget ℚ) lifted from rfl,
    StrongCoefficientMatroid.native_toWeak]

theorem missing_long : ¬ lifted.Long :=
  fun h ↦ not_strong ((WeakCoefficientMatroid.long_mk point weak).mp h)

variable {i : Fin M.eRank.toNat → Fin 6} (hi : i ∈ Realization.bases M)

theorem failure : ¬ Invertible strong.native_ground hi :=
  fun h ↦ missing_long (long_of_invertible _ _ h rank lifted support)

/-- No elements are identified, even though the full inverse fails. -/
theorem same_elements : Function.Bijective (comparison strong.native_ground hi) :=
  comparison_bijective _ _

theorem extra_relation :
    ∃ t : Multiset (Realization.UniversalIdyll strong.native_ground hi),
      IsNull t ∧ ¬ ShortNull.Generated t := by
  by_contra! h
  exact failure hi ((invertible_iff_generated _ _).mpr h)

/-- The same six-label support admits a short map out of the strong
presentation whose image does not satisfy every long relation. -/
theorem short_failure :
    ∃ f : Realization.UniversalIdyll strong.native_ground hi →*₀ ShortNull ℚ,
      ∃ h : ShortNull.Preserves f,
        ¬ (ShortNull.weakMap f h (Realization.universalAt strong.native_ground hi rank).toWeak).Long := by
  obtain ⟨g,hg,_⟩ := Realization.initial_at strong.native_ground hi rank strong rfl
  let f := lift.comp g.toMonoidWithZeroHom
  have h : ShortNull.Preserves f := by
    intro t ht hn
    have hu := preserves (t.map g) (g.map_null ht)
      (by rwa [nonzeroCount_map _ g.map_eq_zero_iff])
    rw [Multiset.map_map] at hu
    exact hu
  refine ⟨f,h,?_⟩
  suffices ShortNull.weakMap f h (Realization.universalAt strong.native_ground hi rank).toWeak =
      lifted by rw [this]; exact missing_long
  apply ShortNull.weakEquiv.injective
  let P := (Realization.universalAt strong.native_ground hi rank).toWeak
  let Q := ShortNull.weakEquiv.symm P
  have he : (ShortNull.forget ℚ).comp (ShortNull.homEquiv.symm ⟨f,h⟩) =
      g.comp (ShortNull.forget _) := by ext; rfl
  change WeakCoefficientMatroid.map (ShortNull.forget ℚ)
    (WeakCoefficientMatroid.map (ShortNull.homEquiv.symm ⟨f,h⟩) Q) = strong.toWeak
  rw [← WeakCoefficientMatroid.map_comp,he,WeakCoefficientMatroid.map_comp,
    show WeakCoefficientMatroid.map (ShortNull.forget _) Q = P from
      ShortNull.weakEquiv.apply_symm_apply _]
  exact (StrongCoefficientMatroid.toWeak_map g _).symm.trans
    (congrArg StrongCoefficientMatroid.toWeak hg)

end Examples.MatroidWeakIdyll
