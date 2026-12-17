import Applications.Matroid.FoundationComparison
import Examples.MatroidWeakIdyll
import Examples.MatroidRescalingClasses

/-! # What survives ordinary short generation on a foundation -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidWeakFoundation
open Applications.Matroid Coefficients ExchangeNormalization PluckerBand.Realization

section Four
open MatroidRescaling MatroidUniversalIdyll FourPoint
variable {i : Fin M.eRank.toNat → Fin 4} (hi : i ∈ bases M) (c : Choice M M.eRank.toNat)
local notation "B" => StrongFoundation.Carrier (StrongCoefficientMatroid.native_ground (four 2)) hi c

theorem generated : ∀ t : Multiset B, IsNull t → ShortNull.Generated t :=
  (WeakFoundation.generated_iff _ _ _).mpr (MatroidWeakIdyll.four_point i hi)

/-- For this rank-two matroid every short-preserving map already
preserves all finite null sums, so we recover the same two ratios. -/
def pairEquiv {F : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F] :
    Hom (ShortNull B) F ≃ NullPair F :=
  let e : Hom (ShortNull B) F ≃ Hom B F :=
    { toFun := fun f ↦
        { toMonoidWithZeroHom := f.toMonoidWithZeroHom
          map_null := fun h ↦ f.map_null (generated hi c _ h) }
      invFun := fun f ↦ f.comp (ShortNull.forget B)
      left_inv _ := rfl
      right_inv _ := rfl }
  e.trans (MatroidRescalingClasses.fourEquiv hi c)

end Four

section Six
open MatroidWeakIdyll
variable {i : Fin M.eRank.toNat → Fin 6} (hi : i ∈ bases M) (c : Choice M M.eRank.toNat)

theorem extra_relation :
    ∃ t : Multiset (StrongFoundation.Carrier strong.native_ground hi c),
      IsNull t ∧ ¬ ShortNull.Generated t := by
  by_contra! h
  exact failure hi ((WeakFoundation.generated_iff _ _ _).mp h)

/-- The six-label class is classified by the short foundation, but
no rescaling of any strong point can represent that class. -/
theorem separation :
    ∃ a : WeakRescalingClasses M 3 (ShortNull ℚ),
      (∃ f : Hom (WeakFoundation.Carrier strong.native_ground hi c) (ShortNull ℚ),
        WeakFoundation.homEquivAt strong.native_ground hi c rank f = a) ∧
      ∀ (Q : StrongCoefficientMatroid (ShortNull ℚ) (Fin 6) 3) (h : Q.toWeak.native = M),
        WeakRescalingClasses.ofRep Q.toWeak h ≠ a := by
  refine ⟨WeakRescalingClasses.ofRep lifted support,?_,?_⟩
  · exact (WeakFoundation.homEquivAt strong.native_ground hi c rank).surjective _
  intro Q h he
  obtain ⟨t,ht⟩ := WeakRescalingClasses.eq_iff.mp he
  exact missing_long ((WeakCoefficientMatroid.long_smul lifted t).mp ⟨Q,ht.symm⟩)

end Six
end Examples.MatroidWeakFoundation
