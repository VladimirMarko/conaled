import SquareKit.SheafGroupoidBundlePullback
import SquareKit.SmoothManifoldChartMono
import SquareKit.SmoothGroupoidBundleAtlas
import SquareKit.SmoothGroupoidRegularRealization

/-! Varying native local models derived from an arbitrary principal bundle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.ManifoldRealization.ChartFamily.GroupoidBundleAtlas
open CategoryTheory EuclideanOpen SmoothOpenSite SheafGroupoid SmoothEtalePullback
open scoped Manifold ContDiff
variable {m n : ℕ} {M A O : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  (B : ChartFamily m M)
  {H : SheafGroupoid.Operations topology} [H.Laws]
  (objects : object n O ≅ H.objects) (arrows : object n A ≅ H.arrows)
  (target : A → O) (ht : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ target)
  (ht_eq : ManifoldRealization.map target ht.contMDiff ≫ objects.hom = arrows.hom ≫ H.target)
  (P : Bundle.Principal H B.realization)

/-- Each section neighborhood has its own target pullback, with no fixed fiber. -/
abbrev LocalModel (i : (charts B P).Index) :=
  Model (nativeObject_smooth objects (principalIso ((atlas B P).domain i))
    (localObject B P i)) ht

/-- The comparison retains every presentation stage of the restricted bundle. -/
def localModelIso (i : (charts B P).Index) :
    object ((atlas B P).domain i).dimension (LocalModel B objects target ht P i) ≅
      Bundle.total (Bundle.reindex P ((atlas B P).chart i)) :=
  derivedRegularModelIso objects arrows (principalIso ((atlas B P).domain i))
    (localObject B P i) target ht ht_eq ≪≫
      asIso (regularization B P i).hom.totalMap

def localProjection (i : (charts B P).Index) :
    LocalModel B objects target ht P i → ordinaryOpen ((atlas B P).domain i) :=
  fun q => q.val.1

omit [IsManifold (modelWithCorners n) ∞ A] in
theorem localProjection_etale (i : (charts B P).Index) :
    IsLocalDiffeomorph (modelWithCorners ((atlas B P).domain i).dimension)
      (modelWithCorners ((atlas B P).domain i).dimension) ∞
      (localProjection B objects target ht P i) :=
  model_first_localDiffeomorph _ ht

/-- The local comparison identifies the actual base projection at every stage. -/
theorem localModelIso_projection (i : (charts B P).Index) :
    (localModelIso B objects arrows target ht ht_eq P i).hom ≫
      Bundle.projection (Bundle.reindex P ((atlas B P).chart i)) =
      ManifoldRealization.map (localProjection B objects target ht P i)
        (localProjection_etale B objects target ht P i).contMDiff ≫
          (principalIso ((atlas B P).domain i)).hom := by
  change ((derivedRegularModelIso objects arrows (principalIso ((atlas B P).domain i))
    (localObject B P i) target ht ht_eq).hom ≫ (regularization B P i).hom.totalMap) ≫ _ = _
  rw [Category.assoc, Bundle.Map.totalMap_projection]
  exact regularModelIso_projection objects arrows _ _ _ _ target ht _ ht_eq

/-- The chart into the original total sheaf uses the actual restriction map. -/
def localTotalMap (i : (charts B P).Index) :
    object ((atlas B P).domain i).dimension (LocalModel B objects target ht P i) ⟶ Bundle.total P :=
  (localModelIso B objects arrows target ht ht_eq P i).hom ≫
    Bundle.reindexTotalMap P ((atlas B P).chart i)

theorem localTotalMap_projection (i : (charts B P).Index) :
    localTotalMap B objects arrows target ht ht_eq P i ≫ Bundle.projection P =
      ManifoldRealization.map (localProjection B objects target ht P i)
        (localProjection_etale B objects target ht P i).contMDiff ≫
          (principalIso ((atlas B P).domain i)).hom ≫ (atlas B P).chart i := by
  rw [localTotalMap, Category.assoc, Bundle.reindexTotalMap_projection,
    ← Category.assoc, localModelIso_projection, Category.assoc]

/-- Local model charts are cartesian over the actual base charts. -/
theorem localTotal_isPullback (i : (charts B P).Index) :
    IsPullback (localTotalMap B objects arrows target ht ht_eq P i)
      (ManifoldRealization.map (localProjection B objects target ht P i)
        (localProjection_etale B objects target ht P i).contMDiff)
      (Bundle.projection P) ((principalIso ((atlas B P).domain i)).hom ≫ (atlas B P).chart i) :=
  (Bundle.reindex_isPullback P ((atlas B P).chart i)).of_iso'
    (localModelIso B objects arrows target ht ht_eq P i) (Iso.refl _)
    (principalIso ((atlas B P).domain i)) (Iso.refl _)
    (by simp [localTotalMap]) (localModelIso_projection B objects arrows target ht ht_eq P i)
    (by simp) (by simp)

instance localTotalMap_mono (i : (charts B P).Index) :
    Mono (localTotalMap B objects arrows target ht ht_eq P i) := by
  have : Mono ((atlas B P).chart i) := by
    change Mono ((charts B P).charts.chart i ≫ ((charts B P).comparison B).hom)
    infer_instance
  exact (localTotal_isPullback B objects arrows target ht ht_eq P i).mono_fst_of_mono

end SquareKit.ManifoldRealization.ChartFamily.GroupoidBundleAtlas
