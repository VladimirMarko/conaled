import Applications.Matroid.DegreeSection

/-! # Splitting universal units into foundation units and free label degrees -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.StrongFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization
variable {E : Type*} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)

local notation "A" => UniversalIdyll hE hi
local notation "B" => Carrier hE hi c

theorem project_degreeSection (d : (componentTotals M).ker) :
    (project hE hi c).onUnits (degreeSection hE hi c d) = 1 :=
  project_liftParameters hE hi c _

theorem degree_inclusion (v : Bˣ) :
    labelDegree hE hi ((inclusion hE hi c).onUnits v) = 1 :=
  (fixed_iff_degree hE hi c _).mp (Units.ext v.val.fixed)

theorem project_inclusion_unit (v : Bˣ) :
    (project hE hi c).onUnits ((inclusion hE hi c).onUnits v) = v :=
  congrArg (fun f ↦ Hom.onUnits f v) (project_inclusion hE hi c)

theorem unit_ext {u v : Aˣ}
    (hp : (project hE hi c).onUnits u = (project hE hi c).onUnits v)
    (hd : labelDegree hE hi u = labelDegree hE hi v) : u = v := by
  have hf := (fixed_iff_degree hE hi c (u/v)).mpr (by rw [map_div,hd,div_self'])
  have hx : (project hE hi c).onUnits (u/v) = 1 := by rw [map_div,hp,div_self']
  apply div_eq_one.mp
  rw [← hf]
  exact (congrArg (inclusion hE hi c).onUnits hx).trans (map_one _)

/-- The chosen foundation projection and the intrinsic degree determine
a unit. Restriction to nonroots suppresses the redundant root entries. -/
def unitSplitting : Aˣ ≃* (Bˣ × LabelLattice c.Nonroot) where
  toFun u := ((project hE hi c).onUnits u,freeDegree c (labelDegree hE hi u))
  invFun v := (inclusion hE hi c).onUnits v.1 * liftParameters hE hi c v.2
  left_inv u := by
    apply unit_ext hE hi c
    · rw [map_mul,project_inclusion_unit,project_liftParameters,mul_one]
    apply ext_nonroot c
    · rw [componentTotals_degree,componentTotals_degree]
    rw [map_mul,degree_inclusion,one_mul]
    exact degree_liftParameters hE hi c _
  right_inv v := by
    apply Prod.ext
    · exact (map_mul (project hE hi c).onUnits _ _).trans (by
        rw [project_inclusion_unit,project_liftParameters,mul_one])
    change freeDegree c (labelDegree hE hi _) = _
    rw [map_mul,degree_inclusion,one_mul]
    exact funext (degree_liftParameters hE hi c _)
  map_mul' _ _ := by simp [Prod.mk_mul_mk]

theorem unitSplitting_section (d : (componentTotals M).ker) :
    unitSplitting hE hi c (degreeSection hE hi c d) = (1,freeDegree c d.val) := by
  simp [unitSplitting,project_degreeSection,labelDegree_section]

theorem unitSplitting_inclusion (v : Bˣ) :
    unitSplitting hE hi c ((inclusion hE hi c).onUnits v) = (v,1) := by
  simp [unitSplitting,project_inclusion_unit,degree_inclusion]

/-- The two splittings pair by ordinary evaluation and the label character. -/
theorem evaluate_unit {F : Type*} [CommMonoidWithZero F] [NullRelation F] [Band F]
    (f : Hom A F) (v : Bˣ) (d : LabelLattice c.Nonroot) :
    f.onUnits ((unitSplitting hE hi c).symm (v,d)) =
      (bandPointSplitting hE hi c f).1.onUnits v * character (bandPointSplitting hE hi c f).2 d := by
  change f.onUnits ((inclusion hE hi c).onUnits v * liftParameters hE hi c d) =
    (f.comp (inclusion hE hi c)).onUnits v * character (f.onUnits ∘ parameterUnit hE hi c) d
  rw [map_mul]
  congr 1
  simp [liftParameters,character,labelProduct,map_prod,map_zpow]

variable {j : Fin M.eRank.toNat → E} (hj : j ∈ bases M)

theorem parameter_pivot (x : c.Nonroot) :
    (pivot hE hi hj).onUnits (parameterUnit hE hj c x) = parameterUnit hE hi c x := by
  have h := c.parameters_map (universal hE hj).val (universal hE hj).property (pivot hE hi hj)
  have he : classify hE hj (pivot hE hi hj) = universal hE hi :=
    Subtype.ext (pivot_universal hE hi hj)
  exact congrFun (h.symm.trans (congrArg (fun Q ↦ c.parameters Q.val Q.property) he)) x

theorem lift_pivot (d : LabelLattice c.Nonroot) :
    (pivot hE hi hj).onUnits (liftParameters hE hj c d) = liftParameters hE hi c d := by
  simp [liftParameters,character,labelProduct,map_prod,map_zpow,parameter_pivot]

theorem degree_pivot (u : (UniversalIdyll hE hj)ˣ) :
    labelDegree hE hi ((pivot hE hi hj).onUnits u) = labelDegree hE hj u := by
  let c := defaultChoice M
  obtain ⟨⟨v,d⟩,rfl⟩ := (unitSplitting hE hj c).symm.surjective u
  have hin : (pivot hE hi hj).onUnits ((inclusion hE hj c).onUnits v) =
      (inclusion hE hi c).onUnits ((compare hE hj c hi c).onUnits v) :=
    congrArg (fun f ↦ Hom.onUnits f v) (inclusion_compare hE hj c hi c).symm
  change labelDegree hE hi ((pivot hE hi hj).onUnits
    ((inclusion hE hj c).onUnits v * liftParameters hE hj c d)) =
      labelDegree hE hj ((inclusion hE hj c).onUnits v * liftParameters hE hj c d)
  rw [map_mul,hin,lift_pivot,map_mul,map_mul,degree_inclusion,degree_inclusion]
  apply ext_nonroot c
  · rw [one_mul,one_mul,componentTotals_degree,componentTotals_degree]
  rw [one_mul,one_mul]
  intro x
  rw [degree_liftParameters,degree_liftParameters]

end Applications.Matroid.StrongFoundation
