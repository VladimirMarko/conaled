import Applications.Matroid.FourPointTract
import Applications.Matroid.Sign
import Examples.MatroidFourPoint

/-! # How much of a labelled orbit survives the first ratio? -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointTract
open Applications.Matroid Applications.Matroid.Coefficients Applications.Matroid.FourPoint

def positive : NullPair SignType :=
  ⟨(1,1), by simp [SignTract.null_iff, SignTract.epsilon]⟩

def mixed : NullPair SignType :=
  ⟨(1,-1), by simp [SignTract.null_iff, SignTract.epsilon]⟩

/-- The first ratio agrees, but no label weights align the two sign configurations. -/
theorem first_ratio_insufficient :
    (positive.realize.val.crossRatio 0 1 2 3 = mixed.realize.val.crossRatio 0 1 2 3) ∧
    ¬ ∃ t : Fin 4 → SignTypeˣ, t • positive.realize.val = mixed.realize.val := by
  have hp := NullPair.recover positive
  have hm := NullPair.recover mixed
  constructor
  · exact (congrArg Prod.fst hp).trans (congrArg Prod.fst hm.symm)
  · rw [strong_iff positive.realize.property mixed.realize.property]
    intro h
    have he : (1 : SignType) = -1 := Option.some.inj
      ((congrArg Prod.snd hp.symm).trans (h.2.trans (congrArg Prod.snd hm)))
    exact absurd he (by decide)

/-- Both signs have the same image over Krasner. -/
example :
    ∃ t : Fin 4 → Krasnerˣ,
      t • StrongCoefficientMatroid.map (Krasner.support SignType) positive.realize.val =
        StrongCoefficientMatroid.map (Krasner.support SignType) mixed.realize.val := by
  rw [strong_map_iff _ positive.realize.property mixed.realize.property]
  have hp := NullPair.recover positive
  have hm := NullPair.recover mixed
  refine ⟨congrArg _ first_ratio_insufficient.1, ?_⟩
  rw [show positive.realize.val.crossRatio 0 3 2 1 = some 1 from congrArg Prod.snd hp,
      show mixed.realize.val.crossRatio 0 3 2 1 = some (-1) from congrArg Prod.snd hm]
  rw [← SignTract.epsilon, Option.map_some, Option.map_some, Hom.map_epsilon,
    Krasner.epsilon_eq_one, Hom.map_one]

example {K : Type*} [Field K] [CharP K 2] (o : StrongOrbits K) :
    (strongPairEquiv o).val.2 = 1 + (strongEquiv o).val := by
  rw [strongPairEquiv_field, CharTwo.sub_eq_add]

theorem no_binary_nullPair : IsEmpty (NullPair (ZMod 2)) :=
  ⟨fun z ↦ MatroidFourPoint.empty_parameter.false (weakEquiv (weakPairEquiv.symm z))⟩

end Examples.MatroidFourPointTract
