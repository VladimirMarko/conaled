import Applications.Matroid.DegreeSplitting
import Examples.MatroidQuadrangleRatios

/-! # Two free parameters on six labels with four components -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidDegreeSplitting
open Applications.Matroid ExchangeNormalization PluckerBand.Realization StrongFoundation
open MatroidQuadrangleRatios Coefficients

abbrev Labels := Fin 4 ⊕ Fin 2

def color : Labels → Multiplicative ℤ
  | .inl i => Multiplicative.ofAdd (![0,1,1,2] i)
  | .inr _ => Multiplicative.ofAdd 3

theorem color_constant : ConstantOnExchanges N color := by
  apply (labelProduct_constant_iff N color).mp
  refine ⟨Multiplicative.ofAdd 6,?_⟩
  intro B hb
  obtain ⟨i,hi,hj,j,rfl⟩ := (bases_iff _).mp hb
  rw [labelProduct_insert _ (by simp [left,right,hj]),
    labelProduct_insert _ (by simp [left,right])]
  have hr : labelProduct color {right j} = color (right j) := by simp [labelProduct]
  rw [hr]
  fin_cases i <;> first | contradiction | rfl

def representatives : Fin 4 → Labels := ![left 0,left 1,left 3,right 0]

theorem four_components : Function.Bijective (component N ∘ representatives) := by
  have h₁ : component N (left 1) = component N (left 2) :=
    component_eq_of_exchange N ⟨_,square.base,square.first.inside,square.first.outside,
      square.first.base⟩
  have h₂ : component N (right 0) = component N (right 1) :=
    component_eq_of_exchange N ⟨_,square.base,square.second.inside,square.second.outside,
      square.second.base⟩
  constructor
  · intro i j h
    have hc : color (representatives i) = color (representatives j) := color_constant.eq h
    have hin : ∀ x y, color (representatives x) = color (representatives y) → x = y := by decide
    exact hin _ _ hc
  intro z
  induction z using Quotient.inductionOn with
  | _ x =>
    change ∃ i, component N (representatives i) = component N x
    cases x with
    | inl x =>
      fin_cases x
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨1,h₁⟩
      · exact ⟨2,rfl⟩
    | inr x =>
      fin_cases x
      · exact ⟨3,rfl⟩
      · exact ⟨3,h₂⟩

theorem two_parameters (c : Choice N N.eRank.toNat) : Nat.card c.Nonroot = 2 := by
  have h := c.card_nonroot
  rw [← Nat.card_congr (Equiv.ofBijective _ four_components),Nat.card_sum] at h
  rw [Nat.card_fin,Nat.card_fin] at h
  omega

def choice := defaultChoice N

def slots : Fin 2 ≃ choice.Nonroot :=
  Classical.choice (Finite.card_eq.mp (by rw [Nat.card_fin,two_parameters]))

def pivotTuple := choice.listing.tuple square.B

theorem pivot_base : pivotTuple ∈ bases N := by
  change N.IsBase (Set.range pivotTuple)
  rw [pivotTuple,choice.listing.image square.base]
  exact square.base

/-- Choose both exponents freely, with no change to the foundation. -/
theorem independent_degrees (a b : ℤ) :
    ∃ u : (UniversalIdyll ground pivot_base)ˣ,
      (project ground pivot_base choice).onUnits u = 1 ∧
      (labelDegree ground pivot_base u (slots 0)).toAdd = a ∧
      (labelDegree ground pivot_base u (slots 1)).toAdd = b := by
  let d : LabelLattice choice.Nonroot := fun x ↦ Multiplicative.ofAdd (![a,b] (slots.symm x))
  refine ⟨liftParameters ground pivot_base choice d,project_liftParameters _ _ _ _,?_⟩
  rw [degree_liftParameters,degree_liftParameters]
  simp [d]

/-- Independent scalar values at these slots work over every band,
provided a foundation point has been given. -/
def twoUnits {F : Type*} [CommMonoidWithZero F] [NullRelation F] [Band F] :
    Hom (UniversalIdyll ground pivot_base) F ≃
      Hom (Carrier ground pivot_base choice) F × (Fin 2 → Fˣ) :=
  (bandPointSplitting ground pivot_base choice).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr slots.symm (Equiv.refl _)))

end Examples.MatroidDegreeSplitting
