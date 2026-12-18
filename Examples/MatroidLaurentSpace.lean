import Applications.Geometry.FoundationFamily
import Examples.MatroidDegreeSplitting

/-! # Zero and two Laurent variables on actual realization spaces -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidLaurentSpace
open Applications.Matroid Coefficients ExchangeNormalization StrongFoundation
open PluckerBand.Realization CategoryTheory

abbrev empty := _root_.Matroid.emptyOn (Fin 0)
def noSlots : Fin 0 ≃ (defaultChoice empty).Nonroot :=
  Equiv.equivOfIsEmpty _ _

/-- The matroid on the empty ground has no Laurent variables. -/
def emptySpace {i : Fin empty.eRank.toNat → Fin 0} (hi : i ∈ bases empty) :
    space i (bases empty) ≅ baseSpace (by ext x; exact Fin.elim0 x) hi (defaultChoice empty) :=
  spaceIso _ hi (defaultChoice empty) noSlots

open MatroidDegreeSplitting MatroidQuadrangleRatios
local notation "B" => foundationBand ground pivot_base choice

def swapped := (Equiv.swap (0 : Fin 2) 1).trans slots

theorem swap_preserves_labels :
    LaurentBand.reorder B slots swapped ≪≫ laurentIso ground pivot_base choice swapped =
      laurentIso ground pivot_base choice slots :=
  laurent_reorder _ _ _ _ _

theorem first_unit :
    ((LaurentBand.presentation B slots).compare (presentation ground pivot_base choice)).onUnits
        ((LaurentBand.presentation B slots).unit (slots 0)) =
      parameterUnit ground pivot_base choice (slots 0) :=
  laurent_unit _ _ _ _ _

def product : Limits.IsLimit (productCone ground pivot_base choice) :=
  productLimit _ _ _

variable (S : BandSpace.Scheme) (g : S.space ⟶ baseSpace ground pivot_base choice)

/-- Prescribe both global units without changing the foundation map. -/
theorem prescribe (a b : (S.space.enrichment.obj ⊤)ˣ) :
    ∃ F : Classes (bases N) S.space.enrichment.sheaf,
      let p := familySplitting ground pivot_base choice S F
      p.1 = g ∧ p.2 (slots 0) = a ∧ p.2 (slots 1) = b := by
  obtain ⟨F,h⟩ := (familySplitting ground pivot_base choice S).surjective
    (g,fun x ↦ ![a,b] (slots.symm x))
  exact ⟨F,by simp [h]⟩

theorem section_values :
    familySplitting ground pivot_base choice S
      (classification pivot_base S (g ≫ normalized ground pivot_base choice)) = (g,fun _ ↦ 1) :=
  family_normalized _ _ _ _ _

theorem pull_first {T : BandSpace.Scheme} (f : T.space ⟶ S.space)
    (F : Classes (bases N) S.space.enrichment.sheaf) :
    (familySplitting ground pivot_base choice T
      (pullback (BandScalarSheaf.ScalarMap.ofSpaceMap f) F)).2 (slots 0) =
    (f.toMap.app ⊤).onUnits ((familySplitting ground pivot_base choice S F).2 (slots 0)) := by
  rw [family_pullback]
  rfl

end Examples.MatroidLaurentSpace
