import SquareKit.SmoothEtalePullbackSheets
import SquareKit.SmoothProjectionDiffeomorph
import SquareKit.SmoothManifoldDiffeomorph

/-! The ordinary pullback along an étale map has the base dimension.
Its sheet atlas agrees smoothly with the transverse realization. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothEtalePullback
open CategoryTheory ManifoldRealization SmoothTransversePullback
open scoped Manifold ContDiff
variable {m n k : ℕ} {M N B X : Type}
  [TopologicalSpace M] [ChartedSpace (Space m) M] [IsManifold (modelWithCorners m) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Space n) N] [IsManifold (modelWithCorners n) ∞ N]
  [TopologicalSpace B] [ChartedSpace (Space n) B] [IsManifold (modelWithCorners n) ∞ B]
  [TopologicalSpace X] [ChartedSpace (Space k) X]
  {f : M → B} {g : N → B}
  (hf : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ f)
  (hg : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ g)

include hg in
omit [TopologicalSpace M] [ChartedSpace (Space m) M] [IsManifold (modelWithCorners m) ∞ M]
  [IsManifold (modelWithCorners n) ∞ N] [IsManifold (modelWithCorners n) ∞ B] in
theorem smooth_of_etale_comp (h : X → N) (hc : Continuous h)
    (hs : ContMDiff (modelWithCorners k) (modelWithCorners n) ∞ (g ∘ h)) :
    ContMDiff (modelWithCorners k) (modelWithCorners n) ∞ h := by
  intro x
  let e := hg (h x)
  have hi := e.contMDiffAt_localInverse.comp x (hs x)
  exact hi.congr_of_eventuallyEq (e.localInverse_eventuallyEq_left.comp_tendsto hc.continuousAt).symm

def Model (_hf : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞ f)
    (_hg : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ g) : Type := Pullback f g
instance modelTopology : TopologicalSpace (Model hf hg) := inferInstanceAs (TopologicalSpace (Pullback f g))

def toModel (q : Pullback f g) : Model hf hg := q
def fromModel (q : Model hf hg) : Pullback f g := q

def sheets : SmoothLocalHomeomorph.ProjectionSheets
    (fun q : Model hf hg => fst (fromModel hf hg q)) where
  sheet q := Classical.choose (first_isLocalHomeomorph hf.continuous hg.isLocalHomeomorph q)
  mem_source q := (Classical.choose_spec (first_isLocalHomeomorph hf.continuous hg.isLocalHomeomorph q)).1
  projection q := (Classical.choose_spec (first_isLocalHomeomorph hf.continuous hg.isLocalHomeomorph q)).2.symm

instance modelCharts : ChartedSpace (Space m) (Model hf hg) := (sheets hf hg).chartedSpace
instance modelManifold : IsManifold (modelWithCorners m) ∞ (Model hf hg) := (sheets hf hg).isManifold

theorem fromModel_smooth :
    letI := SmoothTransversePullback.chartedSpace hf hg.contMDiff (transverse f hg)
    ContMDiff (modelWithCorners m) (modelWithCorners (m+n-n)) ∞ (fromModel hf hg) := by
  rw [smooth_iff_components]
  refine ⟨(sheets hf hg).smooth_proj, ?_⟩
  apply smooth_of_etale_comp (X := Model hf hg) hg (snd ∘ fromModel hf hg)
    (SmoothTransversePullback.continuous_snd.comp (show Continuous (fromModel hf hg) from continuous_id))
  have he : g ∘ (snd ∘ fromModel hf hg) = f ∘ (fst ∘ fromModel hf hg) :=
    funext fun q => q.property.symm
  rw [he]
  exact hf.comp (sheets hf hg).smooth_proj

theorem toModel_smooth :
    letI := SmoothTransversePullback.chartedSpace hf hg.contMDiff (transverse f hg)
    ContMDiff (modelWithCorners (m+n-n)) (modelWithCorners m) ∞ (toModel hf hg) := by
  let := SmoothTransversePullback.chartedSpace hf hg.contMDiff (transverse f hg)
  exact (sheets hf hg).smooth_of_proj (toModel hf hg) continuous_id
    (smooth_fst hf hg.contMDiff (transverse f hg))

def modelDiffeomorph :
    letI := SmoothTransversePullback.chartedSpace hf hg.contMDiff (transverse f hg)
    Diffeomorph (modelWithCorners (m+n-n)) (modelWithCorners m) (Pullback f g) (Model hf hg) ∞ := by
  let := SmoothTransversePullback.chartedSpace hf hg.contMDiff (transverse f hg)
  exact { toFun := toModel hf hg
          invFun := fromModel hf hg
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          contMDiff_toFun := toModel_smooth hf hg
          contMDiff_invFun := fromModel_smooth hf hg }

/-- The normalized atlas represents the actual sheaf pullback at every stage. -/
def modelComparisonIso : object m (Model hf hg) ≅ Realization.target hf hg.contMDiff := by
  letI := SmoothTransversePullback.chartedSpace hf hg.contMDiff (transverse f hg)
  letI := SmoothTransversePullback.isManifold hf hg.contMDiff (transverse f hg)
  exact (diffeomorphIso (modelDiffeomorph hf hg)).symm ≪≫ comparisonIso f hg hf

omit [IsManifold (modelWithCorners n) ∞ N] [IsManifold (modelWithCorners n) ∞ B] in
/-- The first projection is étale for the normalized smooth structure. -/
theorem model_first_localDiffeomorph :
    IsLocalDiffeomorph (modelWithCorners m) (modelWithCorners m) ∞
      (fun q : Model hf hg => fst (fromModel hf hg q)) :=
  (sheets hf hg).localDiffeomorph

/-- The normalized model's actual second projection is smooth. -/
theorem model_second_smooth : ContMDiff (modelWithCorners m) (modelWithCorners n) ∞
    (fun q : Model hf hg => (fromModel hf hg q).val.2) := by
  let := SmoothTransversePullback.chartedSpace hf hg.contMDiff (transverse f hg)
  exact (smooth_snd hf hg.contMDiff (transverse f hg)).comp (fromModel_smooth hf hg)

/-- The two ordinary projections give a pullback square at every sheaf stage. -/
theorem model_isPullback : CategoryTheory.IsPullback
    (map (fun q : Model hf hg => q.val.1) (sheets hf hg).smooth_proj)
    (map (fun q : Model hf hg => q.val.2) (model_second_smooth hf hg))
    (map f hf) (map g hg.contMDiff) := by
  let := SmoothTransversePullback.chartedSpace hf hg.contMDiff (transverse f hg)
  let := SmoothTransversePullback.isManifold hf hg.contMDiff (transverse f hg)
  refine (Realization.isPullback hf hg.contMDiff (transverse f hg)).of_iso'
    (diffeomorphIso (modelDiffeomorph hf hg)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id]
    change map (fromModel hf hg) (fromModel_smooth hf hg) ≫
      map fst (smooth_fst hf hg.contMDiff (transverse f hg)) = _
    rw [← map_comp]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id]
    change map (fromModel hf hg) (fromModel_smooth hf hg) ≫
      map snd (smooth_snd hf hg.contMDiff (transverse f hg)) = _
    rw [← map_comp]
    rfl
  · simp
  · simp

end SquareKit.SmoothEtalePullback
