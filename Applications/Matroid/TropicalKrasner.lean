import Applications.Matroid.Krasner
import Applications.Matroid.Tropical

/-! # The trivial valuation on Krasner coefficients -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.Krasner
variable (Γ : Type*) [LinearOrderedCommGroupWithZero Γ]

/-- Every nonzero entry goes to one, so a nonzero maximum is repeated. -/
def tropical : Hom Krasner (TropicalValue Γ) where
  toMonoidWithZeroHom := WithZero.lift' 1
  map_null {s} hs := by
    classical
    let f : Krasner →*₀ TropicalValue Γ := WithZero.lift' 1
    intro a t ht
    obtain ⟨x,hx,rfl,rfl⟩ := (Multiset.map_eq_cons f s t a).mpr ht
    rcases eq_zero_or_one x with rfl | rfl
    · rw [map_zero]; exact zero_le
    rw [map_one]
    apply Multiset.le_sup
    apply Multiset.mem_map.mpr
    refine ⟨1,?_,map_one f⟩
    by_contra h
    have hz : nonzeroCount (s.erase 1) = 0 := (nonzeroCount_eq_zero _).mpr fun y hy ↦
      (eq_zero_or_one y).resolve_right fun he ↦ h (he ▸ hy)
    apply (null_iff s).mp hs
    rw [← Multiset.cons_erase hx,nonzeroCount_cons]
    simpa using hz

end Applications.Matroid.Coefficients.Krasner
