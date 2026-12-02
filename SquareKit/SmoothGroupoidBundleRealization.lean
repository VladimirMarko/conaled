import SquareKit.SmoothGroupoidBundleLocalModel
import SquareKit.SmoothManifoldChartDiffeomorph
import SquareKit.SmoothEtaleGluingComparison

/-! Global realization of arbitrary principal bundles for realized étale groupoids. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothGroupoidBundleRealization
open CategoryTheory ManifoldRealization SheafGroupoid
open ManifoldRealization.ChartFamily
open scoped Manifold ContDiff
variable {m n : ℕ} {M A O : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M] [IsManifold (modelWithCorners m) ∞ M]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  {H : SheafGroupoid.Operations SmoothOpenSite.topology} [H.Laws]
  (objects : object n O ≅ H.objects) (arrows : object n A ≅ H.arrows)
  (target : A → O) (ht : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ target)
  (ht_eq : ManifoldRealization.map target ht.contMDiff ≫ objects.hom = arrows.hom ≫ H.target)
  (P : Bundle.Principal H (object m M))

abbrev baseCharts : ChartFamily m M := .preferred
abbrev refined := GroupoidBundleAtlas.charts (baseCharts (m := m) (M := M)) P
abbrev Opens (i : (refined P).Index) := chartSource ((refined P).chart i)
def sourceBaseIso (i : (refined P).Index) : object m (Opens P i) ≅
    EuclideanOpen.embedding.obj ((GroupoidBundleAtlas.atlas baseCharts P).domain i) :=
  (diffeomorphIso (chartSourceDiffeomorph ((refined P).chart i) ((refined P).smooth i))).symm ≪≫
    principalIso ((GroupoidBundleAtlas.atlas baseCharts P).domain i)

abbrev localObject (i : (refined P).Index) := GroupoidBundleAtlas.localObject baseCharts P i

abbrev localSmooth (i : (refined P).Index) :=
  SmoothEtalePullback.nativeObject_smooth objects (sourceBaseIso P i) (localObject P i)

abbrev LocalModel (i : (refined P).Index) := SmoothEtalePullback.Model (localSmooth objects P i) ht

abbrev localProjection (i : (refined P).Index) : LocalModel objects target ht P i → Opens P i :=
  fun x => x.val.1

omit [IsManifold (modelWithCorners n) ∞ A] in
theorem localProjection_etale (i : (refined P).Index) :
    IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞ (localProjection objects target ht P i) :=
  SmoothEtalePullback.model_first_localDiffeomorph (localSmooth objects P i) ht

def localModelIso (i : (refined P).Index) : object m (LocalModel objects target ht P i) ≅
    Bundle.total (Bundle.reindex P ((GroupoidBundleAtlas.atlas baseCharts P).chart i)) :=
  SmoothEtalePullback.derivedRegularModelIso objects arrows (sourceBaseIso P i) (localObject P i) target ht ht_eq ≪≫
    asIso (GroupoidBundleAtlas.regularization baseCharts P i).hom.totalMap

theorem localModelIso_projection (i : (refined P).Index) :
    (localModelIso objects arrows target ht ht_eq P i).hom ≫
      Bundle.projection (Bundle.reindex P ((GroupoidBundleAtlas.atlas baseCharts P).chart i)) =
    map (localProjection objects target ht P i) (localProjection_etale objects target ht P i).contMDiff ≫
      (sourceBaseIso P i).hom := by
  change ((SmoothEtalePullback.derivedRegularModelIso objects arrows (sourceBaseIso P i)
    (localObject P i) target ht ht_eq).hom ≫ (GroupoidBundleAtlas.regularization baseCharts P i).hom.totalMap) ≫ _ = _
  rw [Category.assoc, Bundle.Map.totalMap_projection]
  exact SmoothEtalePullback.regularModelIso_projection objects arrows _ _ _ _ target ht _ ht_eq

def localTotal (i : (refined P).Index) : object m (LocalModel objects target ht P i) ⟶ Bundle.total P :=
  (localModelIso objects arrows target ht ht_eq P i).hom ≫
    Bundle.reindexTotalMap P ((GroupoidBundleAtlas.atlas baseCharts P).chart i)

theorem sourceBaseIso_chart (i : (refined P).Index) :
    (sourceBaseIso P i).hom ≫ (GroupoidBundleAtlas.atlas baseCharts P).chart i =
      map (Subtype.val : Opens P i → M) contMDiff_subtype_val := by
  apply (cancel_epi (diffeomorphIso (chartSourceDiffeomorph ((refined P).chart i) ((refined P).smooth i))).hom).mp
  simp only [sourceBaseIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  change (principalIso ((refined P).charts.domain i)).hom ≫
    (refined P).charts.chart i ≫ (atlasIso (refined P)).inv =
      map (chartSourceDiffeomorph ((refined P).chart i) ((refined P).smooth i)) _ ≫
        map (Subtype.val : Opens P i → M) contMDiff_subtype_val
  rw [chart_eq_map, ← map_comp]
  rfl

theorem localSquare (i : (refined P).Index) :
    IsPullback (localTotal objects arrows target ht ht_eq P i)
      (map (localProjection objects target ht P i) (localProjection_etale objects target ht P i).contMDiff)
      (Bundle.projection P) (map (Subtype.val : Opens P i → M) contMDiff_subtype_val) := by
  apply (Bundle.reindex_isPullback P ((GroupoidBundleAtlas.atlas baseCharts P).chart i)).of_iso'
    (localModelIso objects arrows target ht ht_eq P i) (Iso.refl _) (sourceBaseIso P i) (Iso.refl _)
  · simp [localTotal]
  · exact localModelIso_projection objects arrows target ht ht_eq P i
  · simp
  · simpa using sourceBaseIso_chart P i

theorem covers (x : M) : ∃ i, x ∈ Opens P i := (refined P).covers x

instance localTotal_mono (i : (refined P).Index) : Mono (localTotal objects arrows target ht ht_eq P i) :=
  (localSquare objects arrows target ht ht_eq P i).mono_fst_of_mono (by
    rw [← sourceBaseIso_chart P i]
    have : Mono ((GroupoidBundleAtlas.atlas baseCharts P).chart i) := by
      change Mono ((refined P).charts.chart i ≫ ((refined P).comparison baseCharts).hom)
      infer_instance
    infer_instance)

abbrev Total := SmoothEtaleDescentGluing.Total (Opens P) (LocalModel objects target ht P)
  (localProjection objects target ht P) (localProjection_etale objects target ht P)
  (Bundle.projection P) (localTotal objects arrows target ht ht_eq P)
  (localSquare objects arrows target ht ht_eq P)

/-- The representative is derived from the arbitrary input principal sheaf bundle. -/
def realizationIso : object m (Total objects arrows target ht ht_eq P) ≅ Bundle.total P :=
  SmoothEtaleDescentGluing.comparisonIso (Opens P) (LocalModel objects target ht P)
    (localProjection objects target ht P) (localProjection_etale objects target ht P)
    (Bundle.projection P) (localTotal objects arrows target ht ht_eq P)
    (localSquare objects arrows target ht ht_eq P) (covers P)

end SquareKit.SmoothGroupoidBundleRealization
