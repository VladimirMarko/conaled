import Applications.Matroid.ExchangeLoop
import Applications.Matroid.ComponentDegree

/-! # A section of label degree from the chosen paths to roots -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.StrongFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)

local notation "A" => UniversalIdyll hE hi

theorem parameter_degree (x : c.Nonroot) (e : E) [DecidableEq E] :
    labelDegree hE hi (parameterUnit hE hi c x) e =
      (if x.val = e then Multiplicative.ofAdd 1 else 1) /
        (if c.rootOf x = e then Multiplicative.ofAdd 1 else 1) := by
  unfold parameterUnit Choice.parameters weights
  rw [map_inv,Pi.inv_apply,path_degree,inv_div]
  rfl

/-- A degree at a nonroot is lifted by the inverse path to the root. -/
def liftParameters : LabelLattice c.Nonroot →* Aˣ :=
  character (parameterUnit hE hi c)

theorem project_liftParameters (d : LabelLattice c.Nonroot) :
    (project hE hi c).onUnits (liftParameters hE hi c d) = 1 := by
  simp [liftParameters,character,labelProduct,map_prod,map_zpow,parameter_project]

theorem degree_liftParameters (d : LabelLattice c.Nonroot) (x : c.Nonroot) :
    labelDegree hE hi (liftParameters hE hi c d) x = d x := by
  classical
  let f := (Pi.evalMonoidHom (fun _ : E ↦ Multiplicative ℤ) x.val).comp (labelDegree hE hi)
  change f (labelProduct (fun y ↦ parameterUnit hE hi c y ^ (d y).toAdd) Set.univ) = d x
  rw [labelProduct,map_prod,Finset.prod_eq_single x]
  · rw [map_zpow]
    change labelDegree hE hi (parameterUnit hE hi c x) x ^ _ = _
    rw [parameter_degree,ite_eq_left rfl,ite_eq_right x.property.symm,div_one,← ofAdd_zsmul]
    simp
  · intro y _ hy
    have hn : c.rootOf y ≠ x.val := by
      intro he
      exact x.property (by rw [← he,c.rootOf_rootOf])
    rw [map_zpow]
    change labelDegree hE hi (parameterUnit hE hi c y) x ^ _ = _
    rw [parameter_degree,ite_eq_right (mt Subtype.ext hy),ite_eq_right hn,div_one,one_zpow]
  simp

/-- Independent integer coordinates for the componentwise degree kernel. -/
def freeDegree : LabelLattice E →* LabelLattice c.Nonroot :=
  MonoidHom.pi fun x ↦ Pi.evalMonoidHom _ x.val

def degreeSection : (componentTotals M).ker →* Aˣ :=
  (liftParameters hE hi c).comp ((freeDegree c).comp (componentTotals M).ker.subtype)

theorem labelDegree_section (d : (componentTotals M).ker) :
    labelDegree hE hi (degreeSection hE hi c d) = d.val := by
  apply ext_nonroot c
  · exact (componentTotals_degree hE hi _).trans d.property.symm
  exact degree_liftParameters hE hi c (freeDegree c d.val)

theorem labelDegree_range : (labelDegree hE hi).range = (componentTotals M).ker := by
  ext d
  constructor
  · rintro ⟨u,rfl⟩
    exact componentTotals_degree hE hi u
  intro h
  let c := defaultChoice M
  exact ⟨_,labelDegree_section hE hi c ⟨d,h⟩⟩

end Applications.Matroid.StrongFoundation
