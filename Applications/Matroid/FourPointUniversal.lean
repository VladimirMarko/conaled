import Applications.Matroid.UniversalTract
import Applications.Matroid.FourPointSign

/-! # A universal labelled uniform four-point orbit

The object represents the rescaling orbits on fixed labels over tracts.
No identification of families or quotient by permutations is involved.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint.Universal
open Coefficients

variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

/-- The orbit of the explicit strong realization with minors [03] = X and [23] = Y. -/
def point : StrongOrbits Carrier := strongOrbit generators.realize.property

theorem point_ratios : strongPairEquiv point = generators :=
  strongPairEquiv.apply_symm_apply generators

def strong : Hom Carrier F ≃ StrongOrbits F := pairEquiv.trans strongPairEquiv.symm

def weak : Hom Carrier F ≃ WeakOrbits F := pairEquiv.trans weakPairEquiv.symm

theorem forget_strong (f : Hom Carrier F) : forget (strong f) = weak f := by
  simp only [forget, strong, weak, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem strong_apply (f : Hom Carrier F) : strong f = mapStrong f point := by
  rw [mapStrong, point_ratios]
  rfl

theorem weak_apply (f : Hom Carrier F) : weak f = mapWeak f (forget point) := by
  rw [← forget_strong, mapWeak, Equiv.symm_apply_apply, strong_apply]

theorem strong_natural (g : Hom F G) (f : Hom Carrier F) :
    strong (g.comp f) = mapStrong g (strong f) := by
  rw [strong_apply, strong_apply, mapStrong_comp]

theorem weak_natural (g : Hom F G) (f : Hom Carrier F) :
    weak (g.comp f) = mapWeak g (weak f) := by
  rw [← forget_strong, ← forget_strong, strong_natural, mapWeak, Equiv.symm_apply_apply]

theorem unique_strong (o : StrongOrbits F) :
    ∃! f : Hom Carrier F, mapStrong f point = o := by
  simp_rw [← strong_apply]
  rw [strong.existsUnique_congr_left]
  simp

theorem unique_weak (o : WeakOrbits F) :
    ∃! f : Hom Carrier F, mapWeak f (forget point) = o := by
  simp_rw [← weak_apply]
  rw [weak.existsUnique_congr_left]
  simp

variable {K : Type*} [Field K]

def field : Hom Carrier K ≃ Parameter K := strong.trans strongEquiv

theorem field_apply (f : Hom Carrier K) :
    (f X, f Y) = ((field f).val, 1 - (field f).val) := by
  have h := strongPairEquiv_field (strong f)
  rw [strong, Equiv.trans_apply, Equiv.apply_symm_apply] at h
  exact h

theorem weak_field (f : Hom Carrier K) : weakEquiv (weak f) = field f := by
  apply Subtype.ext
  have h := weakPairEquiv_field (weak f)
  rw [weak, Equiv.trans_apply, Equiv.apply_symm_apply] at h
  exact congrArg Prod.fst (h.symm.trans (field_apply f))

end Applications.Matroid.FourPoint.Universal
