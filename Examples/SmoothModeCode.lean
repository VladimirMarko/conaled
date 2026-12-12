import Examples.SmoothExchangeTerm
import SquareKit.Internal.Cubical.SmoothCrispRule

/-! A closed rule term, evaluated at arbitrary arguments. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothModeCode
open CategoryTheory Limits SquareKit.Cubical SmoothModes IndexedTree Points Mixed Decoding Flat
universe u
open SectionSpace (evaluation)

theorem rule {A W : Ordinary.{u}} {p : A ⟶ W}
    (r : Pair.Rule p) :
    let D := δ (Pair.context p)
    let t := source (Pair.display p) (Pair.ends p)
    let a := target (Pair.display p) (Pair.ends p)
    let q := EquivalenceSpace.display t a
    let b := SectionSpace.display (toUnit D) (𝟙 _) q
    ∀ z : D ⟶ EquivalenceSpace.total t a,
      EquivalenceSpace.Represents t a (𝟙 _) z t a r.forward (𝟙 _) (𝟙 _) →
    ∃ s : unitContext ⟶ (SectionSpace.space (toUnit D) (𝟙 _) q).left,
      s ≫ b = 𝟙 _ ∧
      ∀ {V : Ordinary.{u}} (x : V ⟶ D), ∃ y : V ⟶ pullback b (toUnit D),
        y ≫ pullback.fst _ _ = x ≫ toUnit D ≫ s ∧ y ≫ pullback.snd _ _ = x ∧
        y ≫ evaluation (toUnit D) (𝟙 _) q = x ≫ z := by
  intro D t a q b z h
  exact ⟨_, Over.w (SectionSpace.abstractTerm (toUnit D) h.2.1),
    fun x => SectionSpace.abstract_apply (toUnit D) h.2.1 x⟩

abbrev exchangeRule := rule Pair.localRule.{u} SmoothExchangeTerm.localWitness.choose
  SmoothExchangeTerm.localWitness.choose_spec.1
end Examples.SmoothModeCode
