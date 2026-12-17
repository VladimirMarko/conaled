import Applications.Matroid.QuadrangleRatios

/-! # Closed label exchanges and quadrangle observations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients Set ExchangeNormalization PluckerBand.Realization
variable {E F G : Type*} {M : _root_.Matroid E} {r : ℕ} {x : E}
  [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

/-- Replace b by y after making the first change, then reverse
the same replacement witnessed at the original basis. -/
def BasisQuadrangle.loop (Q : BasisQuadrangle M) : Path M Q.b Q.b :=
  .trans (.step Q.A Q.first.base Q.both.inside Q.both.outside Q.both.base)
    (.symm (.step Q.B Q.base Q.second.inside Q.second.outside Q.second.base))

variable [Finite E]

namespace RescalingClasses

/-- Observations retain the chosen basis witnesses on the label path. -/
def holonomy (L : BasisListing M r) (a : RescalingClasses M r F) (p : Path M x x) : Fˣ :=
  Quotient.lift (fun P ↦ p.weight L P.val P.property) (by
    intro P R h
    obtain ⟨t,ht⟩ := eq_iff.mp (show ofRep P.val P.property = ofRep R.val R.property
      from Quotient.sound h)
    have he : P = ⟨t • R.val,by simp [R.property]⟩ := Subtype.ext ht.symm
    subst P
    rw [Path.weight_smul,div_self',one_mul]) a

theorem holonomy_map (L : BasisListing M r) (a : RescalingClasses M r F) (p : Path M x x)
    (f : Hom F G) : holonomy L (map f a) p = f.onUnits (holonomy L a p) := by
  induction a using Quotient.inductionOn with
  | _ P => exact p.weight_map L P.val P.property f

end RescalingClasses

namespace PluckerBand.Realization
variable {i : Fin M.eRank.toNat → E} (hE : M.E = univ) (hi : i ∈ bases M)
  (L : BasisListing M M.eRank.toNat)

local notation "P" => Subtype.val (universal hE hi)

def loopUnit (p : Path M x x) := p.weight L P (universal hE hi).property

/-- For an arbitrary label path all intermediate exponents cancel. -/
theorem path_degree {y : E} (p : Path M x y)
    (e : E) [DecidableEq E] :
    labelDegree hE hi (p.weight L P (universal hE hi).property) e =
      (if y = e then Multiplicative.ofAdd 1 else 1) /
        (if x = e then Multiplicative.ofAdd 1 else 1) := by
  let f := trivialPoint hE hi
  let g := rescaled hE hi f (probe e)
  have he : (classify hE hi g) =
      ⟨probe e • (classify hE hi f).val,by simp [(classify hE hi f).property]⟩ :=
    Subtype.ext (classify_rescaled hE hi f (probe e))
  have hw := congrArg (fun R ↦ p.weight L R.val R.property) he
  dsimp only at hw
  rw [Path.weight_smul L (classify hE hi f).val (classify hE hi f).property] at hw
  let u := p.weight L P (universal hE hi).property
  have h : g.onUnits u = probe e y / probe e x * f.onUnits u :=
    (p.weight_map L P (universal hE hi).property g).symm.trans
      (hw.trans (congrArg (_ * ·) (p.weight_map L P (universal hE hi).property f)))
  change exponent (g.onUnits u / f.onUnits u) = _
  rw [h,mul_div_cancel_right,map_div]
  by_cases hx : x = e <;> by_cases hy : y = e <;> simp [probe,hx,hy]

theorem loopUnit_degree (p : Path M x x) : labelDegree hE hi (loopUnit hE hi L p) = 1 := by
  classical
  funext e
  rw [loopUnit,path_degree,div_self']
  rfl

theorem ratio_loop (Q : BasisQuadrangle M) :
    quadrangleRatio hE hi L Q = loopUnit hE hi L Q.loop := by
  let q := listedUnit hE hi L
  have hr {B C : Set E} (hb : M.IsBase B) (hc : M.IsBase C) :
      ExchangeNormalization.ratio L P B C = (q C / q B).val := by
    rw [Units.val_div_eq_div_val,show (q C).val = _ from listedUnit_val hE hi L hc,
      show (q B).val = _ from listedUnit_val hE hi L hb]
    rfl
  change q Q.B * q Q.D / (q Q.A * q Q.C) =
    Units.mk0 (ExchangeNormalization.ratio L P Q.A Q.D) _ *
      (Units.mk0 (ExchangeNormalization.ratio L P Q.B Q.C) _)⁻¹
  have hu {B C : Set E} (hb : M.IsBase B) (hc : M.IsBase C)
      (hn : ExchangeNormalization.ratio L P B C ≠ 0) :
      Units.mk0 _ hn = q C / q B := Units.ext (hr hb hc)
  refine Eq.trans ?_ (congrArg₂ (fun a b : (UniversalIdyll hE hi)ˣ ↦ a * b⁻¹)
    (hu Q.first.base Q.both.base _) (hu Q.base Q.second.base _)).symm
  rw [inv_div,div_mul_div_comm,mul_comm (q Q.D)]

theorem ratio_degree (Q : BasisQuadrangle M) :
    labelDegree hE hi (quadrangleRatio hE hi L Q) = 1 := by
  rw [ratio_loop,loopUnit_degree]

end PluckerBand.Realization
end Applications.Matroid
