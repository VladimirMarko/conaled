import SquareKit.HomwisePrestackification.Universal

/-!
# The remaining effective object-descent step

These statements use the original topology and its arbitrary covering families.
The homwise construction supplies full faithfulness; essential surjectivity
is the separate object-completion obligation.
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.HomwisePrestackification

open CategoryTheory Opposite Bicategory

universe u v r w t
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ X : C, HasSheafify (J.over X) (Type r)]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective (Type r)]
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{r, w})

def descentFullyFaithful {ι : Type t} {X : C} {U : ι → C} (p : ∀ i, U i ⟶ X)
    (hp : Sieve.ofArrows U p ∈ J X) : ((prestackify J F).toDescentData p).FullyFaithful :=
  (prestackify J F).fullyFaithfulToDescentData p hp

/-- This includes empty families and genuinely jointly covering families. -/
theorem descent_isEquivalence_iff {ι : Type t} {X : C} {U : ι → C} (p : ∀ i, U i ⟶ X)
    (hp : Sieve.ofArrows U p ∈ J X) :
    ((prestackify J F).toDescentData p).IsEquivalence ↔
      ((prestackify J F).toDescentData p).EssSurj := by
  let ff := descentFullyFaithful J F p hp
  let := ff.full
  let := ff.faithful
  constructor
  · intro h
    exact h.essSurj
  · intro h
    exact { }

/-- Effective object descent on the original covering sieves is exactly what
remains for the constructed prestack to be a stack. -/
theorem isStack_iff_effective :
    (prestackify J F).IsStack J ↔
      ∀ (X : C) (R : Sieve X), R ∈ J X →
        ((prestackify J F).toDescentData (fun (p : R.arrows.category) => p.obj.hom)).EssSurj := by
  constructor
  · intro h X R hR
    exact h.essSurj_of_sieve R hR
  · intro h
    exact { essSurj_of_sieve := fun {X} R hR => h X R hR }

end SquareKit.HomwisePrestackification
