import SquareKit.SheafGroupoidRegularPullback
import SquareKit.SmoothEtalePullbackModel
import SquareKit.SmoothManifoldFullFaithfulness
/-! All-stage representability of regular bundles by ordinary étale pullbacks. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothEtalePullback
open CategoryTheory ManifoldRealization SmoothTransversePullback
open scoped Manifold ContDiff
variable {m n : ℕ} {M A O : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M] [IsManifold (modelWithCorners m) ∞ M]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  {H : SheafGroupoid.Operations SmoothOpenSite.topology} [H.Laws]
  (objects : object n O ≅ H.objects) (arrows : object n A ≅ H.arrows)
  {X : Sheaf SmoothOpenSite.topology Type} (base : object m M ≅ X)
  (k : H.Object X)
  (f : M → O) (hf : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ f)
  (target : A → O) (ht : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ target)
  (hf_eq : ManifoldRealization.map f hf ≫ objects.hom = base.hom ≫ k.map)
  (ht_eq : ManifoldRealization.map target ht.contMDiff ≫ objects.hom = arrows.hom ≫ H.target)

include hf_eq ht_eq in
omit [H.Laws] in
theorem regular_geometric_pullback : IsPullback
    (Realization.first hf ht.contMDiff (transverse f ht) ≫ base.hom)
    (Realization.second hf ht.contMDiff (transverse f ht) ≫ arrows.hom)
    k.map H.target :=
  (Realization.isPullback hf ht.contMDiff (transverse f ht)).of_iso
    (Iso.refl _) base arrows objects
    (by simp) (by simp) (by simpa using hf_eq) ht_eq

/-- Every regular bundle is represented by the actual étale target pullback. -/
def regularRealizationIso : realization f ht hf ≅
    SheafGroupoid.Bundle.total (SheafGroupoid.Bundle.regular H k) :=
  (regular_geometric_pullback objects arrows base k f hf target ht hf_eq ht_eq).isoPullback ≪≫
    (SheafGroupoid.Bundle.regular_isPullback H k).isoPullback.symm

theorem regularRealizationIso_projection :
    (regularRealizationIso objects arrows base k f hf target ht hf_eq ht_eq).hom ≫
      SheafGroupoid.Bundle.projection (SheafGroupoid.Bundle.regular H k) =
      Realization.first hf ht.contMDiff (transverse f ht) ≫ base.hom := by
  rw [← (SheafGroupoid.Bundle.regular_isPullback H k).isoPullback_hom_fst]
  simp only [regularRealizationIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact (regular_geometric_pullback objects arrows base k f hf target ht hf_eq ht_eq).isoPullback_hom_fst

/-- The comparison also preserves the actual groupoid arrow. -/
theorem regularRealizationIso_arrow :
    (regularRealizationIso objects arrows base k f hf target ht hf_eq ht_eq).hom ≫
      SheafGroupoid.Bundle.regularArrowProjection H k =
      Realization.second hf ht.contMDiff (transverse f ht) ≫ arrows.hom := by
  rw [← (SheafGroupoid.Bundle.regular_isPullback H k).isoPullback_hom_snd]
  simp only [regularRealizationIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  exact (regular_geometric_pullback objects arrows base k f hf target ht hf_eq ht_eq).isoPullback_hom_snd

/-- The same regular bundle has the base-dimension étale model. -/
def regularModelIso : object m (Model hf ht) ≅
    SheafGroupoid.Bundle.total (SheafGroupoid.Bundle.regular H k) := by
  letI := SmoothTransversePullback.chartedSpace hf ht.contMDiff (transverse f ht)
  letI := SmoothTransversePullback.isManifold hf ht.contMDiff (transverse f ht)
  exact (diffeomorphIso (modelDiffeomorph hf ht)).symm ≪≫
    regularRealizationIso objects arrows base k f hf target ht hf_eq ht_eq

theorem regularModelIso_projection :
    (regularModelIso objects arrows base k f hf target ht hf_eq ht_eq).hom ≫
      SheafGroupoid.Bundle.projection (SheafGroupoid.Bundle.regular H k) =
      ManifoldRealization.map (fun q : Model hf ht => fst (fromModel hf ht q))
        (sheets hf ht).smooth_proj ≫ base.hom := by
  let := SmoothTransversePullback.chartedSpace hf ht.contMDiff (transverse f ht)
  let := SmoothTransversePullback.isManifold hf ht.contMDiff (transverse f ht)
  change (ManifoldRealization.map (fromModel hf ht) (fromModel_smooth hf ht) ≫
    (regularRealizationIso objects arrows base k f hf target ht hf_eq ht_eq).hom) ≫ _ = _
  rw [Category.assoc, regularRealizationIso_projection, ← Category.assoc]
  change (ManifoldRealization.map (fromModel hf ht) (fromModel_smooth hf ht) ≫
    ManifoldRealization.map fst (smooth_fst hf ht.contMDiff (transverse f ht))) ≫ _ = _
  rw [← map_comp]
  rfl


/-- The local object supplies its native map by full faithfulness. -/
def nativeObject : M → O := reconstruct (base.hom ≫ k.map ≫ objects.inv)

omit [H.Laws] in
theorem nativeObject_smooth :
    ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ (nativeObject objects base k) :=
  reconstruct_smooth _

omit [H.Laws] in
theorem nativeObject_equation :
    ManifoldRealization.map (nativeObject objects base k) (nativeObject_smooth objects base k) ≫
      objects.hom = base.hom ≫ k.map := by
  change ManifoldRealization.map (reconstruct (base.hom ≫ k.map ≫ objects.inv))
    (reconstruct_smooth _) ≫ objects.hom = _
  rw [map_reconstruct]
  simp

/-- A regular bundle determines its manifold without a supplied native anchor map. -/
def derivedRegularModelIso :
    object m (Model (nativeObject_smooth objects base k) ht) ≅
      SheafGroupoid.Bundle.total (SheafGroupoid.Bundle.regular H k) :=
  regularModelIso objects arrows base k (nativeObject objects base k)
    (nativeObject_smooth objects base k) target ht (nativeObject_equation objects base k) ht_eq

include ht_eq in
omit [H.Laws] in
/-- The represented groupoid unit makes the actual target map surjective. -/
theorem target_surjective : Function.Surjective target := by
  let u : O → A := reconstruct (objects.hom ≫ H.unit ≫ arrows.inv)
  have hu : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ u := reconstruct_smooth _
  have hm : map u hu ≫ map target ht.contMDiff = 𝟙 (object n O) := by
    apply (cancel_mono objects.hom).mp
    rw [Category.assoc, ht_eq]
    change map (reconstruct (objects.hom ≫ H.unit ≫ arrows.inv)) (reconstruct_smooth _) ≫
      (arrows.hom ≫ H.target) = _
    rw [map_reconstruct]
    simp [Category.assoc, H.unit_target]
  have he : target ∘ u = id := map_injective (ht.contMDiff.comp hu) contMDiff_id
    ((map_comp u target hu ht.contMDiff).trans (hm.trans map_id.symm))
  exact fun x => ⟨u x, congrFun he x⟩

end SquareKit.SmoothEtalePullback
