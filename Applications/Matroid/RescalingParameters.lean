import Applications.Matroid.RootParameters
import Applications.Matroid.FixedDegree

/-! # Splitting the points of the universal idyll by root parameters -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.UnitIdyll
variable {R : Type*} [CommMonoidWithZero R] [NullRelation R]

/-- For a nontrivial band, a unit in the induced idyll is exactly
a unit of the original band. -/
private def unitEquiv [Nontrivial R] : (UnitIdyll R)ˣ ≃ Rˣ :=
  Equiv.ofBijective (UnitIdyll.inclusion R).onUnits (by
    refine ⟨fun x y h ↦ Units.ext (UnitIdyll.injective (congrArg Units.val h)),?_⟩
    intro u
    exact ⟨WithZero.unitsWithZeroEquiv.symm u,Units.ext rfl⟩)

/-- To split maps out of an idyll into a nontrivial band it suffices
to split maps into its units with zero. -/
theorem split_bijective [Nontrivial R] {X A I : Type*}
    [CommGroupWithZero X] [NullRelation X] [CommGroupWithZero A] [NullRelation A]
    (b : Hom A X) (u : I → Xˣ)
    (h : Function.Bijective (fun f : Hom X (UnitIdyll R) ↦ (f.comp b,f.onUnits ∘ u))) :
    Function.Bijective (fun f : Hom X R ↦ (f.comp b,f.onUnits ∘ u)) := by
  let e : Hom X R ≃ Hom A R × (I → Rˣ) :=
    homEquiv.symm.trans ((Equiv.ofBijective _ h).trans
      (Equiv.prodCongr homEquiv (Equiv.arrowCongr (Equiv.refl _) unitEquiv)))
  suffices he : (fun f : Hom X R ↦ (f.comp b,f.onUnits ∘ u)) = e from he.symm ▸ e.bijective
  funext f
  obtain ⟨g,rfl⟩ := homEquiv.surjective f
  simp only [e,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

end Applications.Matroid.Coefficients.UnitIdyll

namespace Applications.Matroid.StrongFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)
  {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Band G] [Tract G]

local notation "A" => UniversalIdyll hE hi
local notation "B" => Carrier hE hi c
local notation "P" => Subtype.val (universal hE hi)

/-- The inverses of the chosen path products at the universal point. -/
def parameterUnit : c.Nonroot → Aˣ :=
  c.parameters P (universal hE hi).property

/-- The first coordinate remembers all foundation null relations.
The second is unconstrained. -/
def pointSplitting : Hom A F ≃ Hom B F × (c.Nonroot → Fˣ) :=
  (classify hE hi).trans (c.pointEquiv.trans
    (Equiv.prodCongr (homEquiv hE hi c).symm (Equiv.refl _)))

theorem pointSplitting_apply (f : Hom A F) :
    pointSplitting hE hi c f =
      (f.comp (inclusion hE hi c),f.onUnits ∘ parameterUnit hE hi c) := by
  apply Prod.ext
  · exact (homEquiv hE hi c).symm_apply_eq.mpr (restrict hE hi c f).symm
  exact c.parameters_map P (universal hE hi).property f

theorem pointSplitting_natural (f : Hom A F) (g : Hom F G) :
    pointSplitting hE hi c (g.comp f) =
      (g.comp (pointSplitting hE hi c f).1,g.onUnits ∘ (pointSplitting hE hi c f).2) := by
  rw [pointSplitting_apply,pointSplitting_apply]
  rfl

/-- Reconstruct the coefficient map by rescaling the normalized point. -/
theorem pointSplitting_symm (f : Hom B F) (t : c.Nonroot → Fˣ) :
    (pointSplitting hE hi c).symm (f,t) =
      rescaled hE hi (f.comp (project hE hi c)) (c.fill t) := by
  apply congrArg (classify hE hi).symm
  apply Subtype.ext
  exact congrArg (c.fill t • ·) (congrArg Subtype.val (extend hE hi c f)).symm

theorem parameter_project (x : c.Nonroot) :
    (project hE hi c).onUnits (parameterUnit hE hi c x) = 1 := by
  have h := pointSplitting_apply hE hi c (project hE hi c)
  have he := congrArg Prod.snd h
  change c.parameters (classify hE hi (project hE hi c)).val _ =
    (project hE hi c).onUnits ∘ parameterUnit hE hi c at he
  have hp := extend hE hi c (Hom.id B)
  erw [Hom.id_comp] at hp
  erw [hp,c.parameters_repr] at he
  exact congrFun he.symm x

variable {R S : Type*} [CommMonoidWithZero R] [NullRelation R] [Band R]
  [CommMonoidWithZero S] [NullRelation S] [Band S]

/-- The same observations split maps into any band. Since the
universal source consists of units and zero, these are fixed-support
algebra maps, even when the target has nonunits. -/
def bandPointSplitting : Hom A R ≃ Hom B R × (c.Nonroot → Rˣ) :=
  Equiv.ofBijective (fun f ↦ (f.comp (inclusion hE hi c),f.onUnits ∘ parameterUnit hE hi c)) (by
    rcases subsingleton_or_nontrivial R with h|h
    · constructor
      · exact fun _ _ _ ↦ Hom.ext fun _ ↦ Subsingleton.elim _ _
      rintro ⟨f,t⟩
      exact ⟨f.comp (project hE hi c),Prod.ext (Hom.ext fun _ ↦ Subsingleton.elim _ _)
        (funext fun _ ↦ Units.ext (Subsingleton.elim _ _))⟩
    let _ : Tract (UnitIdyll R) := tractOfBand _
    apply UnitIdyll.split_bijective
    simpa only [show (fun f : Hom A (UnitIdyll R) ↦
      (f.comp (inclusion hE hi c),f.onUnits ∘ parameterUnit hE hi c)) =
      ⇑(pointSplitting hE hi c) from funext fun f ↦ (pointSplitting_apply hE hi c f).symm]
      using (pointSplitting hE hi c (F := UnitIdyll R)).bijective)

theorem bandPointSplitting_natural (f : Hom A R) (g : Hom R S) :
    bandPointSplitting hE hi c (g.comp f) =
      (g.comp (bandPointSplitting hE hi c f).1,g.onUnits ∘ (bandPointSplitting hE hi c f).2) :=
  rfl

end Applications.Matroid.StrongFoundation
