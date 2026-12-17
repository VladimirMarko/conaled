import Applications.Matroid.WeakPresentation
import Applications.Matroid.UnitIdyll

/-! # Descent to units for presentations with fixed support -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients

namespace Coefficients.FreeBand
variable {I B : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {R : Multiset (Carrier I) → Prop} {U : Set I}

/-- Any relations satisfied by a family of units and zeros are reflected
by the unit idyll, including relations with arbitrarily many terms. -/
theorem Satisfies.lift [Nontrivial B] {q : I → B} (h : Satisfies R q)
    (hu : ∀ i, IsUnit (q i) ∨ q i = 0) :
    Satisfies R (fun i ↦ UnitIdyll.lift _ (hu i)) := by
  let p := fun i ↦ UnitIdyll.lift _ (hu i)
  have he : (UnitIdyll.inclusion B).comp (evaluate p) = evaluate q := by
    apply hom_ext
    intro i
    change UnitIdyll.inclusion B (evaluate p (generator I i)) = _
    rw [evaluate_generator,evaluate_generator]
    exact UnitIdyll.inclusion_lift _ _
  intro s hs
  rw [UnitIdyll.null_iff,Multiset.map_map]
  change IsNull (s.map ((UnitIdyll.inclusion B).comp (evaluate p)))
  rw [he]
  exact h s hs

/-- An arbitrary localized presentation is an idyll unless it collapses,
provided each generator outside the denominator set vanishes. -/
theorem localized_unit_or_zero (hz : ∀ i ∉ U, sectionOf R U i = 0) (a : Localized R U) :
    IsUnit a ∨ a = 0 := by
  let A := Localized R U
  cases subsingleton_or_nontrivial (Localized R U) with
  | inl h => exact Or.inr (Subsingleton.elim _ _)
  | inr h =>
    let q := localizedEquiv R U (Hom.id A)
    have hu (i) : IsUnit (q.val i) ∨ q.val i = 0 := (em (i ∈ U)).imp (q.property.2 i) (hz i)
    let p := fun i ↦ UnitIdyll.lift _ (hu i)
    have hp (i) (hi : i ∈ U) : IsUnit (p i) := by
      apply isUnit_iff_ne_zero.mpr
      intro he
      apply (q.property.2 i hi).ne_zero
      exact (UnitIdyll.inclusion_lift _ (hu i)).symm.trans
        ((congrArg (UnitIdyll.inclusion A) he).trans (Hom.map_zero _))
    let b := (⟨p,q.property.1.lift hu,hp⟩ :
      {v : I → UnitIdyll A // Satisfies R v ∧ ∀ i ∈ U, IsUnit (v i)})
    let f := (localizedEquiv R U).symm b
    have hf : (UnitIdyll.inclusion A).comp f = Hom.id A := by
      apply (localizedEquiv R U).injective
      apply Subtype.ext
      funext i
      change UnitIdyll.inclusion A ((localizedEquiv R U f).val i) = q.val i
      rw [show localizedEquiv R U f = b from Equiv.apply_symm_apply _ _]
      exact UnitIdyll.inclusion_lift _ (hu i)
    exact (UnitIdyll.range_iff a).mp ⟨f a,congrArg (fun g : Hom A A ↦ g a) hf⟩

end Coefficients.FreeBand

namespace PluckerBand.WeakRealization
variable {E : Type*} {r : ℕ} (j : Fin r → E) (U : Set (Fin r → E))

theorem unit_or_zero (a : Algebra j U) : IsUnit a ∨ a = 0 :=
  FreeBand.localized_unit_or_zero
    ((satisfies_iff j U _).mp (homEquiv j U (Hom.id _)).property.1).1 a

@[instance_reducible] def group [Nontrivial (Algebra j U)] :
    CommGroupWithZero (Algebra j U) :=
  commGroupWithZeroOfIsUnitOrEqZero (unit_or_zero j U)

end PluckerBand.WeakRealization
end Applications.Matroid
