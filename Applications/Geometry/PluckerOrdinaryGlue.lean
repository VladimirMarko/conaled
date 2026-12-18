import Applications.Geometry.PluckerOrdinaryOverlap
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Limits

/-! Glue the six integral spectra along the base extensions of the band overlaps. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
namespace Applications.Matroid.PluckerCharts.Ordinary

variable (j k : Coordinate)

abbrev affine (j : Coordinate) := Spec (CommRingCat.of (IntegralChart.Carrier j))
abbrev standard (j : Coordinate) := Proj.awayι grading _ (degree j) one_pos

def onChart : Spec (CommRingCat.of (PatchRing j)) ≅ affine j :=
  Scheme.Spec.mapIso (chartEquiv j).toCommRingCatIso.op

def inclusion : affine j ⟶ quadricScheme := (onChart j).inv ≫ standard j

instance : IsOpenImmersion (inclusion j) := by unfold inclusion; infer_instance

lemma image : (inclusion j).opensRange = patch j := by
  unfold inclusion
  rw [Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_of_isIso]
  simpa using Proj.opensRange_awayι grading _ (degree j) one_pos

theorem principal : inclusion j ⁻¹ᵁ patch k =
    PrimeSpectrum.basicOpen (IntegralChart.coordinate j k) := by
  rw [inclusion, Scheme.Hom.comp_preimage, standard, patch,
    Proj.awayι_preimage_basicOpen grading (degree j) one_pos (degree k) one_pos]
  have h : (chartEquiv j).symm (ratio j k) = IntegralChart.coordinate j k := by
    rw [← chartMap_coord]; exact (chartEquiv j).symm_apply_apply (IntegralChart.coordinate j k)
  exact (PrimeSpectrum.comap_basicOpen (chartEquiv j).symm.toRingHom (ratio j k)).trans
    (congrArg PrimeSpectrum.basicOpen h)

def cover : quadricScheme.OpenCover where
  I₀ := Coordinate
  X := affine
  f := inclusion
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun i => inferInstance⟩
    have hx : x ∈ ⨆ i, patch i := by rw [covers]; exact trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    rw [← image] at hi
    exact ⟨i, hi⟩

abbrev glued := cover.gluedCover.glued

def comparison : glued ≅ quadricScheme := asIso cover.fromGlued

theorem comparison_chart : cover.gluedCover.ι j ≫ comparison.hom = inclusion j :=
  cover.ι_fromGlued j

def overIntegers : Over (Spec (CommRingCat.of ℤ)) := Over.mk (specZIsTerminal.from glued)

def overComparison : overIntegers ≅ Over.mk (specZIsTerminal.from quadricScheme) :=
  Over.isoMk comparison (specZIsTerminal.hom_ext _ _)

abbrev shared (j k : Coordinate) := Spec (CommRingCat.of (Extended j k))
def first : shared j k ⟶ affine j := Spec.map (CommRingCat.ofHom (restrictChart j k))
def second : shared j k ⟶ affine k :=
  Spec.map (CommRingCat.ofHom (changePivot j k)) ≫ first k j

abbrev productIso :=
  Proj.pullbackAwayιIso grading (degree j) one_pos (degree k) one_pos rfl

def overlapIso : pullback (standard j) (standard k) ≅ shared j k :=
  productIso j k ≪≫ Scheme.Spec.mapIso (overlapEquiv j k rfl).toCommRingCatIso.op

private theorem left_ring :
    (awayMap grading (degree k) (rfl : variableClass j * variableClass k = _)).comp (chartMap j) =
      (overlapEquiv j k rfl).toRingHom.comp (restrictChart j k) := by
  apply IntegralChart.hom_ext
  intro i
  rw [RingHom.comp_apply, RingHom.comp_apply, restrict_coord, chartMap_coord]
  exact (overlap_coord j k rfl i).symm

private theorem right_ring :
    (awayMap grading (degree j) (mul_comm (variableClass j) (variableClass k))).comp (chartMap k) =
      (overlapEquiv j k rfl).toRingHom.comp ((changePivot j k).comp (restrictChart k j)) := by
  apply IntegralChart.hom_ext
  intro i
  simp only [RingHom.comp_apply, restrict_coord, chartMap_coord, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, compare_pivot, overlap_coord]

private lemma spec_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

private lemma chart_hom : (onChart j).hom = Spec.map (CommRingCat.ofHom (chartMap j)) := rfl
private lemma overlap_hom : (overlapIso j k).hom =
    (productIso j k).hom ≫ Spec.map (CommRingCat.ofHom (overlapEquiv j k rfl).toRingHom) := rfl

private lemma fst_comparison :
    pullback.fst (standard j) (standard k) ≫ (onChart j).hom =
      (overlapIso j k).hom ≫ first j k := by
  rw [chart_hom, overlap_hom]
  unfold standard
  rw [← Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left grading (degree j) one_pos
    (degree k) one_pos rfl, first, Category.assoc, Category.assoc, spec_comp, spec_comp, left_ring]

private lemma snd_comparison :
    pullback.snd (standard j) (standard k) ≫ (onChart k).hom =
      (overlapIso j k).hom ≫ second j k := by
  rw [chart_hom, overlap_hom]
  unfold standard
  rw [← Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right grading (degree j) one_pos
    (degree k) one_pos rfl, second, first, Category.assoc, Category.assoc,
    spec_comp, spec_comp, spec_comp, right_ring]

/-- The two maps used to glue are restriction and the base-extended change of pivot. -/
theorem overlap_pullback : IsPullback (first j k) (second j k) (inclusion j) (inclusion k) := by
  refine (IsPullback.of_hasPullback (standard j) (standard k)).of_iso
    (overlapIso j k) (onChart j) (onChart k) (Iso.refl _)
    (fst_comparison j k) (snd_comparison j k) ?_ ?_
  · simp [inclusion]
  · simp [inclusion]

end Applications.Matroid.PluckerCharts.Ordinary
