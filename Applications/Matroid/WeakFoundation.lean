import Applications.Matroid.WeakRescaling
import Applications.Matroid.StrongFoundation

/-! # A short-generated idyll for weak rescaling classes -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.WeakFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i j : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)
  {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Band F]
  [CommGroupWithZero G] [NullRelation G] [Band G]

local notation "B" => StrongFoundation.Carrier hE hi c

/-- Retain the actual fixed elements, generating their null ideal by short sums. -/
abbrev Carrier := ShortNull B

local notation "D" => Carrier hE hi c

def homEquiv : Hom D F ≃ WeakRescalingClasses M M.eRank.toNat F :=
  LongNull.transfer.trans (StrongFoundation.homEquiv hE hi c)

/-- Transport along the rank equality of a numerical client. -/
def homEquivAt {r : ℕ} (hr : M.eRank.toNat = r) : Hom D F ≃ WeakRescalingClasses M r F :=
  hr ▸ homEquiv hE hi c

def orbit : WeakRescalingClasses M M.eRank.toNat D := homEquiv hE hi c (Hom.id D)

theorem homEquiv_natural (f : Hom D F) (g : Hom F G) :
    homEquiv hE hi c (g.comp f) = WeakRescalingClasses.map g (homEquiv hE hi c f) :=
  StrongFoundation.homEquiv_natural hE hi c (LongNull.transfer f)
    (LongNull.push g.toMonoidWithZeroHom (fun _ h _ ↦ g.map_null h))

theorem homEquiv_apply (f : Hom D F) :
    homEquiv hE hi c f = WeakRescalingClasses.map f (orbit hE hi c) := by
  rw [orbit,← homEquiv_natural,Hom.comp_id]

theorem initial (a : WeakRescalingClasses M M.eRank.toNat F) :
    ∃! f : Hom D F, WeakRescalingClasses.map f (orbit hE hi c) = a := by
  simp only [← homEquiv_apply]
  exact ⟨(homEquiv hE hi c).symm a,(homEquiv hE hi c).apply_symm_apply _,
    fun _ h ↦ (homEquiv hE hi c).injective (h.trans ((homEquiv hE hi c).apply_symm_apply _).symm)⟩

/-- Equivalently use short-preserving maps directly on the strong foundation. -/
def ternaryEquiv :
    {f : B →*₀ F // ShortNull.Preserves f} ≃ WeakRescalingClasses M M.eRank.toNat F :=
  ShortNull.homEquiv.symm.trans (homEquiv hE hi c)

theorem ternary_natural (f : B →*₀ F) (hf : ShortNull.Preserves f)
    (g : F →*₀ G) (hg : ShortNull.Preserves g) :
    ternaryEquiv hE hi c ⟨g.comp f,hg.comp hf⟩ =
      WeakRescalingClasses.push g hg (ternaryEquiv hE hi c ⟨f,hf⟩) := by
  let a := LongNull.transfer (ShortNull.homEquiv.symm ⟨f,hf⟩)
  let b := LongNull.push g hg
  exact StrongFoundation.homEquiv_natural hE hi c a b

/-- The universal class goes to the original strong class, considered
as a weak class over the full coefficient object. -/
theorem forget_orbit :
    WeakRescalingClasses.map (ShortNull.forget B) (orbit hE hi c) =
      RescalingClasses.map (LongNull.inclusion B) (StrongFoundation.orbit hE hi c) := by
  rw [← homEquiv_apply]
  rfl

variable (hj : j ∈ bases M) (d : Choice M M.eRank.toNat)

def compare : Hom D (Carrier hE hj d) :=
  ShortNull.map (StrongFoundation.compare hE hi c hj d)

theorem compare_orbit :
    WeakRescalingClasses.map (compare hE hi c hj d) (orbit hE hi c) = orbit hE hj d := by
  rw [← homEquiv_apply]
  have he := StrongFoundation.compare_orbit hE hi c hj d
  let f := LongNull.transfer (Hom.id (Carrier hE hj d))
  have h := congrArg (RescalingClasses.map f) he
  rw [← RescalingClasses.map_comp] at h
  exact h

theorem compare_inverse :
    (compare hE hj d hi c).comp (compare hE hi c hj d) = Hom.id D := by
  rw [compare,compare,← ShortNull.map_comp,StrongFoundation.compare_inverse,ShortNull.map_id]

theorem compare_comp {k : Fin M.eRank.toNat → E} (hk : k ∈ bases M) (a : Choice M M.eRank.toNat) :
    (compare hE hj d hk a).comp (compare hE hi c hj d) = compare hE hi c hk a := by
  rw [compare,compare,← ShortNull.map_comp,StrongFoundation.compare_comp]
  rfl

end Applications.Matroid.WeakFoundation
