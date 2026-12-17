import Applications.Matroid.FixedDegree
import Examples.MatroidStabilizer

/-! # Fixed signs and degrees invisible over Krasner coefficients -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidLabelDegree
open Set Applications.Matroid Coefficients PluckerBand.Realization
open StrongFoundation ExchangeNormalization MatroidRescaling MatroidStabilizer

example (a : (ZMod 4)ˣ) : (Hom.id (ZMod 4)).onUnits a = a := rfl

section
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)

local notation "A" => UniversalIdyll hE hi

/-- In rank zero the only ordered basis coordinate is the pivot. -/
theorem rank_zero (hr : M.eRank.toNat = 0) (u : Aˣ) :
    (endomorphism hE hi c).onUnits u = u := by
  rw [fixed_iff_degree]
  induction u using universal_unit_induction hE hi with
  | one => exact map_one _
  | sign => exact labelDegree_sign _ _
  | basis j hj =>
    have he : j = i := by
      funext a
      have := a.isLt
      omega
    subst j
    rw [basisUnit_self,map_one]
  | mul ha hb => rw [map_mul,ha,hb,one_mul]
  | inv ha => rw [map_inv,ha,inv_one]

theorem binary_sign (f : Hom A (ZMod 2)) :
    (endomorphism hE hi c).onUnits (signUnit A) = signUnit A ∧
    f.onUnits (signUnit A) = 1 := by
  rw [fixed_iff_degree,labelDegree_sign,Hom.onUnits_sign]
  refine ⟨rfl,Units.ext ?_⟩
  exact (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ (signUnit (ZMod 2)).ne_zero

end

abbrev N := (line 1).native

/-- Choose a listing of either singleton basis of the rational line. -/
def listing (x : Fin 2) := (KrasnerRecovery.base_tuple N (line_basis x)).choose

theorem image (x : Fin 2) : range (listing x) = {x} :=
  (KrasnerRecovery.base_tuple N (line_basis x)).choose_spec.2

theorem listed (x : Fin 2) : listing x ∈ bases N := by
  change N.IsBase (range _)
  rw [image]
  exact line_basis x

local notation "H" => StrongCoefficientMatroid.native_ground (line 1)
local notation "U" => UniversalIdyll H (listed 0)

def other : Uˣ := basisUnit H (listed 0) (listed 1)

theorem nonzero_degree : (labelDegree H (listed 0) other 1).toAdd = 1 ∧
    (labelDegree H (listed 0) other 0).toAdd = -1 := by
  simp [other,labelDegree_basis,image]

/-- All numerical rescalings in one target may miss a moving unit. -/
theorem invisible (c : Choice N N.eRank.toNat) :
    (∀ f : Hom U Krasner, ∀ t : Fin 2 → Krasnerˣ,
      (rescaled H (listed 0) f t).onUnits other = f.onUnits other) ∧
    (endomorphism H (listed 0) c).onUnits other ≠ other := by
  constructor
  · intro f t
    exact Units.ext ((Krasner.eq_one_of_ne_zero (Units.ne_zero _)).trans
      (Krasner.eq_one_of_ne_zero (Units.ne_zero _)).symm)
  rw [Ne,fixed_iff_degree]
  intro h
  have he := nonzero_degree.1
  rw [h] at he
  exact zero_ne_one he

theorem rank : N.eRank.toNat = 1 := by
  have h := KrasnerRecovery.native_rank (StrongCoefficientMatroid.map (Krasner.support ℚ) (line 1))
  rwa [StrongCoefficientMatroid.native_map] at h

/-- The sign is a genuine fixed unit even though binary evaluation
identifies it with one. Both evaluations use the same universal source. -/
theorem sign_specializations (c : Choice N N.eRank.toNat) :
    signUnit U ≠ 1 ∧ (endomorphism H (listed 0) c).onUnits (signUnit U) = signUnit U ∧
      ∃ f : Hom U (ZMod 2), f.onUnits (signUnit U) = 1 := by
  constructor
  · obtain ⟨g,_,_⟩ := initial_at H (listed 0) rank (line 1) rfl
    intro h
    have he := congrArg g.onUnits h
    rw [Hom.onUnits_sign,map_one] at he
    have hn : Tract.epsilon (F := ℚ) = 1 := congrArg Units.val he
    norm_num at hn
  let p := PluckerCoordinates.rankOne (fun _ : Fin 2 ↦ (1 : ZMod 2)) ⟨0,one_ne_zero⟩
  let Q := StrongCoefficientMatroid.mk p (PluckerCoordinates.rankOne_strong _ _)
  have hQ : Q.native = N := by
    apply _root_.Matroid.ext_isBase (Q.native_ground.trans (H).symm)
    intro S _
    change p.IsBase S ↔ (MatroidCoefficients.lineCoordinates 1).IsBase S
    have hv (x : Fin 2) : (![1,1] x : ℚ) = 1 := by fin_cases x <;> rfl
    simp [PluckerCoordinates.IsBase,p,PluckerCoordinates.rankOne,MatroidCoefficients.lineCoordinates,hv]
  obtain ⟨f,_,_⟩ := initial_at H (listed 0) rank Q hQ
  have he := binary_sign H (listed 0) c f
  exact ⟨he.1,f,he.2⟩

end Examples.MatroidLabelDegree
