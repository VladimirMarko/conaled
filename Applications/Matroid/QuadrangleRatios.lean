import Applications.Matroid.FixedDegree
import Applications.Matroid.DegenerateQuadrangle

/-! # Generalized cross ratios in the universal idyll -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand.Realization
open Coefficients Set Quadrangles
variable {E G : Type*} [Finite E] {M : _root_.Matroid E}
  {i j : Fin M.eRank.toNat → E} (hE : M.E = univ) (hi : i ∈ bases M)
  (L : BasisListing M M.eRank.toNat)

local notation "A" => UniversalIdyll hE hi

/-- Ordered coordinates representing the universal projective class. -/
def universalCoordinates : {p : PluckerCoordinates A E M.eRank.toNat // p.Strong} :=
  let q := (homEquiv i (bases M) (Hom.id A)).chart
  strongEquiv ⟨q.val,i,q.property.symm ▸ one_ne_zero⟩

theorem universalCoordinates_bases (S : Set E) :
    M.IsBase S ↔ (universalCoordinates hE hi).val.IsBase S := by
  change M.IsBase S ↔ (universal hE hi).val.native.IsBase S
  rw [(universal hE hi).property]

omit [Finite E] in
theorem listed (B : Set E) (hb : M.IsBase B) : L.tuple B ∈ bases M := by
  change M.IsBase (range _)
  rwa [L.image hb]

/-- Only the restriction to bases enters any ratio. -/
def listedUnit (B : Set E) : Aˣ := by
  classical
  exact if hb : M.IsBase B then basisUnit hE hi (listed L B hb) else 1

theorem listedUnit_eq {B : Set E} (hb : M.IsBase B) :
    listedUnit hE hi L B = basisUnit hE hi (listed L B hb) := by simp [listedUnit,hb]

theorem listedUnit_val {B : Set E} (hb : M.IsBase B) :
    (listedUnit hE hi L B).val = (universalCoordinates hE hi).val (L.tuple B) := by
  rw [listedUnit_eq hE hi L hb,basisUnit_val]
  rfl

/-- Each corner is listed independently. Reordering can introduce
a sign, which is retained among the generators. -/
def quadrangleRatio (Q : BasisQuadrangle M) : Aˣ := Q.ratio (listedUnit hE hi L)

variable [CommGroup G] (π : (UniversalIdyll hE hi)ˣ →* G)

private def extendUnits : A →*₀ WithZero G := by
  classical
  exact (WithZero.map' π).comp (WithZero.withZeroUnitsEquiv (G := A)).symm.toMonoidWithZeroHom

private theorem extendUnits_apply (u : Aˣ) : extendUnits hE hi π u.val = ↑(π u) := by
  classical
  simp [extendUnits]

private theorem extendUnits_sign (hπ : π (signUnit A) = 1) :
    extendUnits hE hi π Tract.epsilon = 1 := by
  change extendUnits hE hi π (signUnit A).val = _
  rw [extendUnits_apply,hπ,WithZero.coe_one]

theorem listedUnit_map (hπ : π (signUnit A) = 1) (hj : j ∈ bases M) :
    π (basisUnit hE hi hj) = π (listedUnit hE hi L (range j)) := by
  apply WithZero.coe_injective
  rw [← extendUnits_apply hE hi π,← extendUnits_apply hE hi π,listedUnit_val hE hi L hj,
    basisUnit_val]
  exact L.sign_free (extendUnits_sign hE hi π hπ) (universalCoordinates hE hi).val
    (KrasnerRecovery.injective_of_base_range M hj) hj

theorem degenerate_ratio (hπ : π (signUnit A) = 1) (Q : BasisQuadrangle M)
    (h : ¬ Q.Nondegenerate) : π (quadrangleRatio hE hi L Q) = 1 := by
  let q := fun B ↦ (↑(π (listedUnit hE hi L B)) : WithZero G)
  have he := Q.degenerate h (universalCoordinates hE hi).property (universalCoordinates_bases hE hi)
    (extendUnits_sign hE hi π hπ) q (by
      intro v hv
      have hv' : v ∈ bases M := hv
      unfold q
      rw [show (universalCoordinates hE hi).val v = (basisUnit hE hi hv').val from
        (basisUnit_val hE hi hv').symm,extendUnits_apply,listedUnit_map hE hi L π hπ hv'])
  rw [quadrangleRatio,Q.map_ratio,Q.ratio_eq_one_iff]
  apply WithZero.coe_injective
  rw [WithZero.coe_mul,WithZero.coe_mul]
  exact he

end Applications.Matroid.PluckerBand.Realization
