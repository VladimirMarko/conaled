import Applications.Geometry.RealizationPoints
import Applications.Matroid.OrderedQuadric
import Examples.MatroidFourPoint
import Examples.MatroidCharts

/-! # Fixed-basis families and a nilpotent nonbasis coordinate -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidRealizationSpace
open CategoryTheory Applications.Matroid Coefficients PluckerBand PluckerCharts.FieldChart
  MatroidRescaling MatroidCoefficients MatroidFourPoint
open PluckerBand.Realization

theorem rank_zero (S : BandSpace.Scheme.{0}) :
    Nonempty (Unique (S.space ⟶ space (Fin.elim0 : Fin 0 → Empty) Set.univ)) := by
  let j : Fin 0 → Empty := Fin.elim0
  let B := S.space.enrichment.obj ⊤
  let := emptyTuple (B := B) j
  let : Unique (Data j Set.univ B) :=
    { default := ⟨⟨default,fun i _ => by
        rw [Subsingleton.elim i j,(default : Chart j B).property]
        exact isUnit_one⟩,fun _ h => (h trivial).elim⟩
      uniq q := Subtype.ext (Subtype.ext (Subsingleton.elim _ _)) }
  exact ⟨((BandAffineMaps.affineTargetEquiv S.locallyAffine).trans
    (Realization.homEquiv j Set.univ)).unique⟩

/-- The actual finite ground contains a loop and two parallel labels. -/
theorem loop_parallel :
    let P := labelledFixture.coordinates
    let M := P.native
    ∃ j : Fin M.eRank.toNat → labelledFixture.ground, j ∈ bases M ∧
      Nonempty (Unique (BandScheme.affine Krasner ⟶ space j (bases M))) ∧
      labelledFixture.native.IsLoop 2 ∧ labelledFixture.native.IsCircuit {0,1} := by
  intro P M
  obtain ⟨j,hj⟩ := exists_pivot M
  exact ⟨j,hj,⟨uniqueKrasner P.native_ground hj⟩,fixture_loop,fixture_parallel_circuit⟩

def U : Set (Fin 2 → Fin 4) := {x | (four 2).native.IsBase (Set.range x)}
def pivot : Fin 2 → Fin 4 := ![0,1]

theorem uniform : ∀ a b : Fin 4, a ≠ b → ![a,b] ∈ U := two_uniform

theorem exists_fourPoint :
    ∃ g : BandScheme.affine ℚ ⟶ space pivot U,
      g ≫ ambient pivot U = idyllPointEquiv.symm (four 2) := by
  have hr := KrasnerRecovery.native_rank (StrongCoefficientMatroid.map (Krasner.support ℚ) (four 2))
  rw [StrongCoefficientMatroid.native_map] at hr
  exact (native_factors_at (four 2).native_ground hr (j := pivot)
    (uniform 0 1 (by decide)) (idyllPointEquiv.symm (four 2))).mpr
      (by rw [Equiv.apply_symm_apply])

def fourPoint := exists_fourPoint.choose

theorem fourPoint_value : idyllPointEquiv (fourPoint ≫ ambient pivot U) = four 2 := by
  unfold fourPoint
  rw [exists_fourPoint.choose_spec,Equiv.apply_symm_apply]

theorem ratio :
    (idyllPointEquiv (fourPoint ≫ ambient pivot U)).crossRatio 0 1 2 3 = some 2 := by
  rw [fourPoint_value,four_ratio]

theorem erase :
    (krasnerPointEquiv ((BandScheme.specMap (Krasner.support ℚ) ≫ fourPoint) ≫
      ambient pivot U)).val = (four 2).native := by
  rw [Category.assoc,krasnerPointEquiv_support,fourPoint_value]

def thick : Primitive (ZMod 4) (Fin 4) 2 :=
  ((quadricChart .p12).symm ((MatroidCharts.integralPoint 2).map
    (Hom.ofRingHom (Int.castRingHom (ZMod 4))))).primitive

def units : Set (Fin 2 → Fin 4) := {x | IsUnit (thick.val.val x)}

theorem pivot_unit : pivot ∈ units := by
  change IsUnit (1 : ZMod 4)
  exact isUnit_one

theorem not_fixed :
    ¬ ∃ g : BandScheme.affine (ZMod 4) ⟶ space pivot units,
      g ≫ ambient pivot units = affinePointEquiv _ _ _ thick.toClass := by
  rw [primitive_factors_iff pivot_unit]
  intro h
  have hz := h.2 (pair .p13) (by
    change ¬ IsUnit (2 : ZMod 4)
    intro hu
    have he := hu.mul (show IsUnit (2 : ZMod 4) from hu)
    rw [show (2 : ZMod 4) * 2 = 0 by decide] at he
    have : Nontrivial (ZMod 4) := ⟨0,1,by decide⟩
    exact he.ne_zero rfl)
  exact (by decide : (2 : ZMod 4) ≠ 0) hz

/-- Every field probe kills the nilpotent entry, yet that entry prevents
factorization over the original band. -/
theorem field_probes {K : Type} [Field K] (f : Hom (ZMod 4) K) :
    ∃ g : BandScheme.affine K ⟶ space pivot units,
      g ≫ ambient pivot units = BandScheme.specMap f ≫ affinePointEquiv _ _ _ thick.toClass := by
  rw [← affinePointEquiv_naturality]
  apply (primitive_factors_iff pivot_unit (thick.map f)).mpr
  refine ⟨fun i hi => IsUnit.map f.toMonoidWithZeroHom hi,?_⟩
  intro i hi
  have hz : thick.val.val i * thick.val.val i = 0 := by
    have h : ∀ a : ZMod 4, ¬ IsUnit a → a*a = 0 := by
      have he : ∀ b : ZMod 4, b = 1 ∨ b = -1 ∨ b*b = 0 := by decide
      intro a ha
      rcases he a with rfl | rfl | hz
      · exact (ha isUnit_one).elim
      · exact (ha isUnit_neg_one).elim
      exact hz
    exact h _ hi
  exact mul_self_eq_zero.mp (by
    change f (thick.val.val i) * f (thick.val.val i) = 0
    rw [← map_mul,hz,map_zero])

end Examples.MatroidRealizationSpace
