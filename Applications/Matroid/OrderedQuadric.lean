import Applications.Matroid.OrderedOverlaps
import Applications.Matroid.PluckerBandQuadric
import Applications.Matroid.PluckerChartOverlap

/-! # Comparison with the six normalized charts

The ordered chart localizes at the chosen minors simultaneously. The
six-coordinate triple chart inverts them successively. Both comparisons
use the same restriction to increasing pairs on points.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand
open Coefficients PluckerCharts.FieldChart
open PluckerCharts (Coordinate)
variable {B C : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]
  [CommMonoidWithZero C] [NullRelation C] [Band C]
  {U : Set (Fin 2 → Fin 4)}

def quadricChart (j : Coordinate) : Chart (pair j) B ≃ PluckerCharts.Chart j B where
  toFun p := ⟨(restrict p.val).val,p.property,(restrict p.val).property⟩
  invFun q := ⟨extend ⟨q.val,q.property.2⟩,(extend_pair _ j).trans q.property.1⟩
  left_inv p := Subtype.ext (quadricEquiv.left_inv p.val)
  right_inv q := Subtype.ext (funext (extend_pair ⟨q.val,q.property.2⟩))

def quadricChartHom (j : Coordinate) :
    Hom (ChartAlgebra (pair j)) B ≃ Hom (PluckerCharts.Algebra j) B :=
  (chartHomEquiv _).trans ((quadricChart j).trans (PluckerCharts.homEquiv j).symm)

theorem quadricChartHom_coordinate (j i : Coordinate) (f : Hom (ChartAlgebra (pair j)) B) :
    quadricChartHom j f (PluckerCharts.coordinate j i) = f (chartCoordinate (pair j) (pair i)) := by
  exact PluckerCharts.homEquiv_symm_coordinate j (quadricChart j (chartHomEquiv _ f)) i

private theorem old_unit (j : Coordinate) (q : Chart (pair j) B) : IsUnit (q.val.val (pair j)) :=
  q.property.symm ▸ isUnit_one

/-- State the denominator set explicitly so the opposite charts use
the very same localization indices, even when two indices coincide. -/
def quadricOverlap (j k : Coordinate) (h : U = {pair j,pair k}) :
    Patch (pair j) U B ≃ PluckerCharts.OverlapPoint j k B where
  toFun p := ⟨quadricChart j p.val,p.property _ (by simp [h])⟩
  invFun q := by
    let p := (quadricChart j).symm q.val
    refine ⟨p,?_⟩
    rw [h]
    rintro i (rfl|hi)
    · exact old_unit j p
    · rw [Set.mem_singleton_iff.mp hi]
      change IsUnit ((quadricChart j p).val k)
      rw [show quadricChart j p = q.val from (quadricChart j).apply_symm_apply q.val]
      exact q.property
  left_inv p := Subtype.ext ((quadricChart j).symm_apply_apply p.val)
  right_inv q := Subtype.ext ((quadricChart j).apply_symm_apply q.val)

def quadricOverlapHom (j k : Coordinate) (h : U = {pair j,pair k}) :
    Hom (PatchAlgebra (pair j) U) B ≃ Hom (PluckerCharts.OverlapAlgebra j k) B :=
  (patchHomEquiv _ U).trans ((quadricOverlap j k h).trans (PluckerCharts.overlapHomEquiv j k).symm)

theorem quadric_transition (j k : Coordinate) (h : U = {pair j,pair k})
    (f : Hom (PatchAlgebra (pair j) U) B) :
    (quadricOverlapHom j k h f).comp (PluckerCharts.transition j k) =
      quadricOverlapHom k j (h.trans (Set.pair_comm _ _))
        (f.comp (transition (pair j) (show pair k ∈ U by simp [h]))) := by
  apply (PluckerCharts.overlapHomEquiv k j).injective
  rw [PluckerCharts.transition_evaluation]
  simp only [quadricOverlapHom,Equiv.trans_apply,Equiv.apply_symm_apply,transition_evaluation]
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact mul_comm _ _

def quadricTriple (j k l : Coordinate) (h : U = {pair j,pair k,pair l}) :
    Patch (pair j) U B ≃ PluckerCharts.TriplePoint j k l B where
  toFun p := ⟨⟨quadricChart j p.val,p.property _ (by simp [h])⟩,p.property _ (by simp [h])⟩
  invFun q := by
    let p := (quadricChart j).symm q.val.val
    have he : quadricChart j p = q.val.val := (quadricChart j).apply_symm_apply _
    refine ⟨p,?_⟩
    rw [h]
    rintro i (rfl|rfl|hi)
    · exact old_unit j p
    · change IsUnit ((quadricChart j p).val k)
      rw [he]
      exact q.val.property
    · rw [Set.mem_singleton_iff.mp hi]
      change IsUnit ((quadricChart j p).val l)
      rw [he]
      exact q.property
  left_inv p := Subtype.ext ((quadricChart j).symm_apply_apply p.val)
  right_inv q := Subtype.ext (Subtype.ext ((quadricChart j).apply_symm_apply q.val.val))

def quadricTripleHom (j k l : Coordinate) (h : U = {pair j,pair k,pair l}) :
    Hom (PatchAlgebra (pair j) U) B ≃ Hom (PluckerCharts.TripleAlgebra j k l) B :=
  (patchHomEquiv _ U).trans ((quadricTriple j k l h).trans
    (PluckerCharts.tripleHomEquiv j k l).symm)

theorem quadric_triple_transition (j k l : Coordinate) (h : U = {pair j,pair k,pair l})
    (f : Hom (PatchAlgebra (pair j) U) B) :
    (quadricTripleHom j k l h f).comp (PluckerCharts.tripleTransition j k l) =
      quadricTripleHom k l j (by rw [h]; ext; simp; tauto)
        (f.comp (transition (pair j) (show pair k ∈ U by simp [h]))) := by
  apply (PluckerCharts.tripleHomEquiv k l j).injective
  rw [PluckerCharts.tripleTransition_evaluation]
  simp only [quadricTripleHom,Equiv.trans_apply,Equiv.apply_symm_apply,transition_evaluation]
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext i
  exact mul_comm _ _

theorem quadricChartHom_natural (j : Coordinate) (f : Hom (ChartAlgebra (pair j)) B)
    (g : Hom B C) : quadricChartHom j (g.comp f) = g.comp (quadricChartHom j f) := by
  apply (PluckerCharts.homEquiv j).injective
  rw [PluckerCharts.homEquiv_natural]
  simp only [quadricChartHom,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem quadricOverlapHom_natural (j k : Coordinate) (h : U = {pair j,pair k})
    (f : Hom (PatchAlgebra (pair j) U) B) (g : Hom B C) :
    quadricOverlapHom j k h (g.comp f) = g.comp (quadricOverlapHom j k h f) := by
  apply (PluckerCharts.overlapHomEquiv j k).injective
  rw [PluckerCharts.overlapHomEquiv_natural]
  simp only [quadricOverlapHom,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem quadricTripleHom_natural (j k l : Coordinate) (h : U = {pair j,pair k,pair l})
    (f : Hom (PatchAlgebra (pair j) U) B) (g : Hom B C) :
    quadricTripleHom j k l h (g.comp f) = g.comp (quadricTripleHom j k l h f) := by
  apply (PluckerCharts.tripleHomEquiv j k l).injective
  rw [PluckerCharts.tripleHomEquiv_natural]
  simp only [quadricTripleHom,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem quadric_restriction (j k l : Coordinate) (h : U = {pair j,pair k,pair l})
    (f : Hom (PatchAlgebra (pair j) U) B) :
    (quadricTripleHom j k l h f).comp (PluckerCharts.pairToTriple j k l) =
      quadricOverlapHom j k rfl (f.comp (restrictPatch (pair j)
        (show ({pair j,pair k} : Set _) ⊆ U by rw [h]; grind))) := by
  apply (PluckerCharts.overlapHomEquiv j k).injective
  have he (g : Hom (PluckerCharts.TripleAlgebra j k l) B) :
      PluckerCharts.overlapHomEquiv j k (g.comp (PluckerCharts.pairToTriple j k l)) =
        (PluckerCharts.tripleHomEquiv j k l g).val := rfl
  rw [he]
  simp only [quadricTripleHom,quadricOverlapHom,Equiv.trans_apply,Equiv.apply_symm_apply,
    restrictPatch_evaluation]
  rfl

end Applications.Matroid.PluckerBand
