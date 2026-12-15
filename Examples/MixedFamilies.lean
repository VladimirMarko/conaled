import Applications.Orbifolds.MixedFamilies

/-! A mixed input and restriction of represented families. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.MixedFamilies
open CategoryTheory SquareKit SmoothAlgebra SmoothPresentationSite EuclideanOpen FormalOpen
open Orbifolds Orbifolds.MixedFamilies
variable (U : Domain)

example (a : Carrier (code U)) :
    forward U (SumCode.inl (code U) P a) = parameter a :=
  congrArg (fun k : Hom (Carrier (code U)) (Double (Carrier (code U))) => k a)
    (forward_parameter U)

def generator (y : MixedProbe.W) : family U ⟶ FormalTangents.line :=
  (lineEquiv _).symm (SumCode.inr (code U) P (encode y))

theorem read_generator (y : MixedProbe.W) : line U (generator U y) = coefficient y := by
  unfold line generator
  refine (congrArg (equivalence U) ((lineEquiv (family U)).apply_symm_apply _)).trans ?_
  refine (congrArg (fun k : Hom (Carrier P) (Double (Carrier (code U))) => k (encode y))
    (forward_probe U)).trans ?_
  exact congrArg (fun t => coefficient (A := Carrier (code U)) t)
    (MixedProbe.coordinates.equiv.apply_symm_apply y)

example : (line U (generator U (MixedProbe.first * MixedProbe.second))).snd.snd = 1 := by
  rw [read_generator]
  change algebraMap ℝ (Carrier (code U)) (MixedProbe.first * MixedProbe.second).snd.snd = _
  rw [MixedProbe.mixed_mul]
  simp [MixedProbe.first,MixedProbe.second]

/-- An arbitrary mixed input coefficient is restricted by ordinary
pullback of functions, even when the other three coefficients vary. -/
example (g : freeAlgebra U.dimension) (x : family U ⟶ FormalTangents.line) :
    (line (subdomain U g) (along U (subInclusion U g) ≫ x)).snd.snd =
      pull U (subInclusion U g) (line U x).snd.snd := by
  rw [line_restrict]
  rfl

end Examples.MixedFamilies
