import Applications.Geometry.PointedMonoidAtlasExtension

/-! # Geometric cover and gluing comparisons for pointed monoid schemes

Global contraction identifies the images of extended intrinsic open immersions.
These image equations control cover refinement and gluing comparisons.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open PointedMonoidAlgebra PointedMonoidSpectrum PointedMonoidSheaf AlgebraicGeometry
open PointedMonoidBaseExtension
universe u
namespace PointedMonoidScheme.Scheme
instance glueι_isOpenImmersion (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, PointedMonoidScheme.LocallyAffine (D.U i)) (i : D.J) :
    SheafedSpace.IsOpenImmersion (glueι D hU i).toHom := D.ιIsOpenImmersion i
end PointedMonoidScheme.Scheme

namespace PointedMonoidAtlasExtension
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A chart representative of a point of the actual ordinary colimit. -/
private def representative (X : PointedMonoidScheme.Scheme.{u}) (x : extension X) :
    Σ i : Chart X, (ordinaryDiagram X).obj i :=
  let h := AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective (ordinaryDiagram X) x
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

private theorem representative_spec (X : PointedMonoidScheme.Scheme.{u}) (x : extension X) :
    chartι X (representative X x).1 (representative X x).2 = x :=
  Classical.choose_spec (Classical.choose_spec
    (AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective (ordinaryDiagram X) x))

/-- The global contraction map, descended from the intrinsic affine-chart contractions. -/
def contraction (X : PointedMonoidScheme.Scheme.{u}) (x : extension X) : X :=
  (representative X x).1.contraction (representative X x).2

/-- Common-refinement point equality proves that global contraction is independent
of the representative used in its definition. -/
@[simp] theorem contraction_chartι (X : PointedMonoidScheme.Scheme.{u}) (i : Chart X)
    (q : (ordinaryDiagram X).obj i) : contraction X (chartι X i q) = i.contraction q := by
  let r := representative X (chartι X i q)
  have hr : chartι X r.1 r.2 = chartι X i q := representative_spec X _
  obtain ⟨k, fk, fi, z, hz, hq⟩ :=
    (AlgebraicGeometry.Scheme.IsLocallyDirected.ι_eq_ι_iff (ordinaryDiagram X)).mp hr
  change r.1.contraction r.2 = i.contraction q
  rw [← hz, ← hq, Chart.contraction_natural, Chart.contraction_natural]

/-- The global ordinary chart image is exactly the inverse image of its intrinsic open. -/
theorem chartι_range (X : PointedMonoidScheme.Scheme.{u}) (i : Chart X) :
    Set.range (chartι X i) = contraction X ⁻¹' i.val := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    change contraction X (chartι X i q) ∈ i.val
    rw [contraction_chartι]
    exact i.contraction_mem q
  · intro hx
    obtain ⟨j, r, rfl⟩ := AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective
      (ordinaryDiagram X) x
    change contraction X (chartι X j r) ∈ i.val at hx
    rw [contraction_chartι] at hx
    obtain ⟨l, hlp, hl⟩ := exists_chart_subset X (i.val ⊓ j.val)
      (j.contraction r) ⟨hx, j.contraction_mem r⟩
    let li : l ⟶ i := homOfLE (hl.trans inf_le_left)
    let lj : l ⟶ j := homOfLE (hl.trans inf_le_right)
    obtain ⟨z, hz⟩ := (Chart.ordinary_transition_range lj).ge hlp
    refine ⟨(ordinaryDiagram X).map li z, ?_⟩
    exact (congrArg (fun f => f z) (colimit.w (ordinaryDiagram X) li)).trans
      ((congrArg (fun f => f z) (colimit.w (ordinaryDiagram X) lj)).symm.trans
        (congrArg (chartι X j) hz))

/-- Local extension into an arbitrary intrinsic scheme respects contraction. -/
theorem contraction_chartMap {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) (q : i.presentation.ordinary) :
    contraction Y (chartMap i f q) = f.toHom.hom.base (i.presentation.specialization q) := by
  change contraction Y (chartι Y (targetChart i f) (OpenPresentation.map (targetLift i f) q)) = _
  rw [contraction_chartι]
  change (targetChart i f).embedding.toHom.hom.base
    ((targetChart i f).presentation.specialization (OpenPresentation.map (targetLift i f) q)) = _
  rw [OpenPresentation.specialization_natural]
  exact congrArg (fun g => g.toHom.hom.base (i.presentation.specialization q)) (targetLift_embedding i f)

/-- Global contraction is natural for every intrinsic scheme morphism. -/
theorem contraction_natural {X Y : PointedMonoidScheme.Scheme.{u}} (f : X ⟶ Y)
    (q : extension X) : contraction Y (map f q) = f.toHom.hom.base (contraction X q) := by
  obtain ⟨i, r, rfl⟩ := AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective
    (ordinaryDiagram X) q
  have h := congrArg (fun g => g r) (chartι_map f i)
  change map f (chartι X i r) = chartMap i (i.embedding ≫ f) r at h
  change contraction Y (map f (chartι X i r)) = f.toHom.hom.base (contraction X (chartι X i r))
  rw [h, contraction_chartMap]
  change f.toHom.hom.base (i.contraction r) = f.toHom.hom.base (contraction X (chartι X i r))
  rw [contraction_chartι]

instance targetLift_isOpenImmersion {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) [SheafedSpace.IsOpenImmersion f.toHom] :
    SheafedSpace.IsOpenImmersion (targetLift i f).toHom := by
  change SheafedSpace.IsOpenImmersion (PointedMonoidScheme.liftOpen _ _ _)
  infer_instance

instance chartMap_isOpenImmersion {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) [SheafedSpace.IsOpenImmersion f.toHom] :
    AlgebraicGeometry.IsOpenImmersion (chartMap i f) := by
  unfold chartMap
  infer_instance

/-- The extended map of an intrinsic affine chart has its exact geometric image. -/
theorem chartMap_range {X Y : PointedMonoidScheme.Scheme.{u}} (i : Chart X)
    (f : i.presentation.toScheme ⟶ Y) [SheafedSpace.IsOpenImmersion f.toHom] :
    Set.range (chartMap i f) = contraction Y ⁻¹' Set.range f.toHom.hom.base := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨i.presentation.specialization r, (contraction_chartMap i f r).symm⟩
  · rintro ⟨x, hx⟩
    let j := targetChart i f
    let g := targetLift i f
    have hq : contraction Y q ∈ j.val := by
      have hf := congrArg (fun h => h.toHom.hom.base x) (targetLift_embedding i f)
      exact hx ▸ hf ▸ j.embedding_range.le ⟨g.toHom.hom.base x, rfl⟩
    obtain ⟨r, rfl⟩ := (chartι_range Y j).ge hq
    have hr : r ∈ Set.range (OpenPresentation.map g) := by
      rw [OpenPresentation.map_range]
      refine ⟨x, (Chart.embedding_isOpenImmersion j).base_open.injective ?_⟩
      have hf := congrArg (fun h => h.toHom.hom.base x) (targetLift_embedding i f)
      exact hf.trans (hx.trans (contraction_chartι Y j r))
    obtain ⟨s, hs⟩ := hr
    exact ⟨s, congrArg (chartι Y j) hs⟩

/-- The image of any extended intrinsic open immersion is the inverse image of
its intrinsic image under global contraction. -/
theorem map_range {X Y : PointedMonoidScheme.Scheme.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f.toHom] :
    Set.range (map f) = contraction Y ⁻¹' Set.range f.toHom.hom.base := by
  ext q
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨contraction X r, (contraction_natural f r).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi, _⟩ := exists_chart_subset X ⊤ x trivial
    obtain ⟨p, hp⟩ := i.embedding_range.ge hi
    have : SheafedSpace.IsOpenImmersion (i.embedding ≫ f).toHom := by
      change SheafedSpace.IsOpenImmersion (i.embedding.toHom ≫ f.toHom)
      infer_instance
    have hq : q ∈ Set.range (chartMap i (i.embedding ≫ f)) := by
      rw [chartMap_range]
      exact ⟨p, (congrArg f.toHom.hom.base hp).trans hx⟩
    obtain ⟨r, hr⟩ := hq
    exact ⟨chartι X i r, (congrArg (fun h => h r) (chartι_map f i)).trans hr⟩

/-- An extended intrinsic open immersion is injective, checked in a common
source chart selected using the global contraction image formula. -/
theorem map_injective {X Y : PointedMonoidScheme.Scheme.{u}} (f : X ⟶ Y)
    [hf : SheafedSpace.IsOpenImmersion f.toHom] : Function.Injective (map f) := by
  intro x y hxy
  have hc : contraction X x = contraction X y := hf.base_open.injective
    ((contraction_natural f x).symm.trans
      ((congrArg (contraction Y) hxy).trans (contraction_natural f y)))
  obtain ⟨i, hi, _⟩ := exists_chart_subset X ⊤ (contraction X x) trivial
  obtain ⟨r, rfl⟩ := (chartι_range X i).ge hi
  obtain ⟨s, rfl⟩ := (chartι_range X i).ge (hc ▸ hi)
  have : SheafedSpace.IsOpenImmersion (i.embedding ≫ f).toHom := by
    change SheafedSpace.IsOpenImmersion (i.embedding.toHom ≫ f.toHom)
    infer_instance
  apply congrArg (chartι X i)
  apply (chartMap i (i.embedding ≫ f)).isOpenEmbedding.injective
  exact (congrArg (fun h => h r) (chartι_map f i)).symm.trans
    (hxy.trans (congrArg (fun h => h s) (chartι_map f i)))

/-- An extended intrinsic open immersion is open, as seen on the actual atlas cover. -/
theorem map_isOpenMap {X Y : PointedMonoidScheme.Scheme.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f.toHom] : IsOpenMap (map f) := by
  intro U hU
  have hi : map f '' U = ⋃ i : Chart X, chartMap i (i.embedding ≫ f) '' ((chartι X i) ⁻¹' U) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, r, rfl⟩ := AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective
        (ordinaryDiagram X) p
      exact Set.mem_iUnion.mpr ⟨i, r, hp, (congrArg (fun g => g r) (chartι_map f i)).symm⟩
    · intro hq
      obtain ⟨i, r, hr, hq⟩ := Set.mem_iUnion.mp hq
      exact ⟨chartι X i r, hr, (congrArg (fun g => g r) (chartι_map f i)).trans hq⟩
  rw [hi]
  apply isOpen_iUnion
  intro i
  have : SheafedSpace.IsOpenImmersion (i.embedding ≫ f).toHom := by
    change SheafedSpace.IsOpenImmersion (i.embedding.toHom ≫ f.toHom)
    infer_instance
  exact (chartMap i (i.embedding ≫ f)).isOpenEmbedding.isOpenMap _ (hU.preimage (by fun_prop))

/-- The actual native stalk maps of an extended open immersion are isomorphisms. -/
instance map_stalk_isIso {X Y : PointedMonoidScheme.Scheme.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f.toHom] (x : extension X) : IsIso ((map f).stalkMap x) := by
  obtain ⟨i, r, rfl⟩ := AlgebraicGeometry.Scheme.IsLocallyDirected.ι_jointly_surjective (ordinaryDiagram X) x
  have : SheafedSpace.IsOpenImmersion (i.embedding ≫ f).toHom := by
    change SheafedSpace.IsOpenImmersion (i.embedding.toHom ≫ f.toHom)
    infer_instance
  have h := AlgebraicGeometry.Scheme.Hom.stalkMap_congr_hom _ _ (chartι_map f i) r
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp, ← IsIso.eq_comp_inv] at h
  change IsIso ((map f).stalkMap (chartι X i r))
  rw [h]
  infer_instance

instance map_isOpenImmersion {X Y : PointedMonoidScheme.Scheme.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f.toHom] : AlgebraicGeometry.IsOpenImmersion (map f) :=
  AlgebraicGeometry.IsOpenImmersion.of_isIso_stalkMap _
    (.of_continuous_injective_isOpenMap (by fun_prop) (map_injective f) (map_isOpenMap f))

/-- Intrinsic open-intersection squares extend to actual ordinary pullbacks. -/
theorem map_isPullback {U V X Y : PointedMonoidScheme.Scheme.{u}}
    (g : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y) (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion iU.toHom] [SheafedSpace.IsOpenImmersion iV.toHom]
    (h : iU ≫ f = g ≫ iV)
    (hr : f.toHom.hom.base ⁻¹' Set.range iV.toHom.hom.base = Set.range iU.toHom.hom.base) :
    IsPullback (map g) (map iU) (map iV) (map f) := by
  apply AlgebraicGeometry.IsOpenImmersion.isPullback
  · rw [← map_comp, ← map_comp, h]
  · apply Opens.ext
    ext q
    change map f q ∈ Set.range (map iV) ↔ q ∈ Set.range (map iU)
    rw [map_range, map_range]
    change contraction Y (map f q) ∈ Set.range iV.toHom.hom.base ↔
      contraction X q ∈ Set.range iU.toHom.hom.base
    rw [contraction_natural, ← hr]
    rfl

/-- Every intrinsic open cover extends to an actual ordinary open cover. -/
def mapOpenCover {ι : Type u} (X : ι → PointedMonoidScheme.Scheme.{u})
    (Y : PointedMonoidScheme.Scheme.{u}) (f : ∀ i, X i ⟶ Y)
    [∀ i, SheafedSpace.IsOpenImmersion (f i).toHom]
    (h : ∀ y : Y, ∃ i x, (f i).toHom.hom.base x = y) : (extension Y).OpenCover where
  I₀ := ι
  X i := extension (X i)
  f i := map (f i)
  mem₀ := by
    rw [AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro q
    obtain ⟨i, x, hx⟩ := h (contraction Y q)
    obtain ⟨r, hr⟩ := (map_range (f i)).ge ⟨x, hx⟩
    exact ⟨i, r, hr⟩

/-- The image equation of a native sheafed-space pullback follows by forgetting
to the actual topological spaces and their underlying sets. -/
theorem native_pullback_range {W X Y Z : PointedMonoidScheme.Space.{u}}
    (a : W ⟶ X) (b : W ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    [SheafedSpace.IsOpenImmersion f] (h : IsPullback a b f g) :
    Set.range b.hom.base = g.hom.base ⁻¹' Set.range f.hom.base := by
  let F := SheafedSpace.forget PointedCommMonCat.{u} ⋙ CategoryTheory.forget TopCat
  exact Types.range_snd_of_isPullback (IsPullback.map F h)

/-- The supplied intrinsic gluing overlap extends to the actual ordinary chart
intersection, including nonaffine overlaps. -/
theorem map_glue_overlap_isPullback (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, PointedMonoidScheme.LocallyAffine (D.U i)) (i j : D.J) :
    IsPullback (map (PointedMonoidScheme.Scheme.glueOverlapLeft D hU i j))
      (map (PointedMonoidScheme.Scheme.glueOverlapRight D hU i j))
      (map (PointedMonoidScheme.Scheme.glueι D hU i))
      (map (PointedMonoidScheme.Scheme.glueι D hU j)) := by
  have : SheafedSpace.IsOpenImmersion (PointedMonoidScheme.Scheme.glueι D hU i).toHom :=
    D.ιIsOpenImmersion i
  have : SheafedSpace.IsOpenImmersion (PointedMonoidScheme.Scheme.glueOverlapRight D hU i j).toHom := by
    change SheafedSpace.IsOpenImmersion (D.t i j ≫ D.f j i)
    infer_instance
  apply map_isPullback
  · exact (PointedMonoidScheme.Scheme.gluePullbackCone D hU i j).condition.symm
  · exact (native_pullback_range (D.f i j) (D.t i j ≫ D.f j i)
      (D.toGlueData.ι i) (D.toGlueData.ι j) (IsPullback.of_isLimit (D.vPullbackConeIsLimit i j))).symm

/-- Extension of each supplied gluing overlap is canonically the ordinary pullback. -/
def glueOverlapIso (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, PointedMonoidScheme.LocallyAffine (D.U i)) (i j : D.J) :
    extension (PointedMonoidScheme.Scheme.glueOverlap D hU i j) ≅
      pullback (map (PointedMonoidScheme.Scheme.glueι D hU i))
        (map (PointedMonoidScheme.Scheme.glueι D hU j)) :=
  (map_glue_overlap_isPullback D hU i j).isoPullback

@[simp] theorem glueOverlapIso_hom_fst (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, PointedMonoidScheme.LocallyAffine (D.U i)) (i j : D.J) :
    (glueOverlapIso D hU i j).hom ≫ pullback.fst _ _ =
      map (PointedMonoidScheme.Scheme.glueOverlapLeft D hU i j) :=
  (map_glue_overlap_isPullback D hU i j).isoPullback_hom_fst

@[simp] theorem glueOverlapIso_hom_snd (D : SheafedSpace.GlueData PointedCommMonCat.{u})
    (hU : ∀ i, PointedMonoidScheme.LocallyAffine (D.U i)) (i j : D.J) :
    (glueOverlapIso D hU i j).hom ≫ pullback.snd _ _ =
      map (PointedMonoidScheme.Scheme.glueOverlapRight D hU i j) :=
  (map_glue_overlap_isPullback D hU i j).isoPullback_hom_snd

section CoverComparison
variable {ι : Type u} (X : ι → PointedMonoidScheme.Scheme.{u})
  (Y : PointedMonoidScheme.Scheme.{u}) (f : ∀ i, X i ⟶ Y)
  [∀ i, SheafedSpace.IsOpenImmersion (f i).toHom]
  (h : ∀ y : Y, ∃ i x, (f i).toHom.hom.base x = y)

/-- Ordinary gluing of the extended charts of an arbitrary intrinsic open cover. -/
def coverGluing : AlgebraicGeometry.Scheme.{u} := (mapOpenCover X Y f h).gluedCover.glued

/-- Actual ordinary gluing recovers the global extension through its chart maps. -/
def coverComparison : coverGluing X Y f h ≅ extension Y := asIso (mapOpenCover X Y f h).fromGlued

/-- The chart equation characterizing the canonical comparison. -/
@[simp] theorem coverComparison_chart (i : ι) :
    (mapOpenCover X Y f h).gluedCover.ι i ≫ (coverComparison X Y f h).hom = map (f i) :=
  (mapOpenCover X Y f h).ι_fromGlued i

/-- Uniqueness of the comparison follows from the actual gluing universal property. -/
theorem coverComparison_unique (g : coverGluing X Y f h ⟶ extension Y)
    (hg : ∀ i, (mapOpenCover X Y f h).gluedCover.ι i ≫ g = map (f i)) :
    g = (coverComparison X Y f h).hom := by
  apply Multicoequalizer.hom_ext (mapOpenCover X Y f h).gluedCover.toGlueData.diagram
  intro i
  exact (hg i).trans (coverComparison_chart X Y f h i).symm

end CoverComparison

section CoverMaps
variable {ι κ ν : Type u}
  (X : ι → PointedMonoidScheme.Scheme.{u}) (Y : PointedMonoidScheme.Scheme.{u}) (f : ∀ i, X i ⟶ Y)
  [∀ i, SheafedSpace.IsOpenImmersion (f i).toHom] (hf : ∀ y : Y, ∃ i x, (f i).toHom.hom.base x = y)
  (W : κ → PointedMonoidScheme.Scheme.{u}) (Z : PointedMonoidScheme.Scheme.{u}) (g : ∀ j, W j ⟶ Z)
  [∀ j, SheafedSpace.IsOpenImmersion (g j).toHom] (hg : ∀ z : Z, ∃ j w, (g j).toHom.hom.base w = z)

/-- Transport a global intrinsic map between the actual gluings of any two covers. -/
def coverMap (F : Y ⟶ Z) : coverGluing X Y f hf ⟶ coverGluing W Z g hg :=
  (coverComparison X Y f hf).hom ≫ map F ≫ (coverComparison W Z g hg).inv

/-- A refinement's primitive chart maps give the chart equations of its canonical comparison. -/
theorem coverMap_chart (F : Y ⟶ Z) (ρ : ι → κ) (r : ∀ i, X i ⟶ W (ρ i))
    (hr : ∀ i, r i ≫ g (ρ i) = f i ≫ F) (i : ι) :
    (mapOpenCover X Y f hf).gluedCover.ι i ≫ coverMap X Y f hf W Z g hg F =
      map (r i) ≫ (mapOpenCover W Z g hg).gluedCover.ι (ρ i) := by
  apply (cancel_mono (coverComparison W Z g hg).hom).mp
  simp only [coverMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, coverComparison_chart, coverComparison_chart,
    ← map_comp, ← map_comp, hr]

/-- The refinement chart equations determine the cover map uniquely. -/
theorem coverMap_unique (F : Y ⟶ Z) (ρ : ι → κ) (r : ∀ i, X i ⟶ W (ρ i))
    (hr : ∀ i, r i ≫ g (ρ i) = f i ≫ F)
    (m : coverGluing X Y f hf ⟶ coverGluing W Z g hg)
    (hm : ∀ i, (mapOpenCover X Y f hf).gluedCover.ι i ≫ m =
      map (r i) ≫ (mapOpenCover W Z g hg).gluedCover.ι (ρ i)) :
    m = coverMap X Y f hf W Z g hg F := by
  apply Multicoequalizer.hom_ext (mapOpenCover X Y f hf).gluedCover.toGlueData.diagram
  intro i
  exact (hm i).trans (coverMap_chart X Y f hf W Z g hg F ρ r hr i).symm

@[simp] theorem coverMap_id : coverMap X Y f hf X Y f hf (𝟙 Y) = 𝟙 _ := by
  simp [coverMap]

variable (V : ν → PointedMonoidScheme.Scheme.{u}) (T : PointedMonoidScheme.Scheme.{u})
  (k : ∀ a, V a ⟶ T) [∀ a, SheafedSpace.IsOpenImmersion (k a).toHom]
  (hk : ∀ t : T, ∃ a v, (k a).toHom.hom.base v = t)

/-- Composition is coherent for arbitrary cover changes, hence for every chain of refinements. -/
theorem coverMap_comp (F : Y ⟶ Z) (G : Z ⟶ T) :
    coverMap X Y f hf W Z g hg F ≫ coverMap W Z g hg V T k hk G =
      coverMap X Y f hf V T k hk (F ≫ G) := by
  simp only [coverMap, Category.assoc, Iso.inv_hom_id_assoc, map_comp]

end CoverMaps

/-- Any two intrinsic open covers give canonically isomorphic ordinary gluings. -/
def coverChangeIso {ι κ : Type u}
    (X : ι → PointedMonoidScheme.Scheme.{u}) (Y : PointedMonoidScheme.Scheme.{u}) (f : ∀ i, X i ⟶ Y)
    [∀ i, SheafedSpace.IsOpenImmersion (f i).toHom] (hf : ∀ y : Y, ∃ i x, (f i).toHom.hom.base x = y)
    (W : κ → PointedMonoidScheme.Scheme.{u}) (g : ∀ j, W j ⟶ Y)
    [∀ j, SheafedSpace.IsOpenImmersion (g j).toHom] (hg : ∀ y : Y, ∃ j w, (g j).toHom.hom.base w = y) :
    coverGluing X Y f hf ≅ coverGluing W Y g hg :=
  coverComparison X Y f hf ≪≫ (coverComparison W Y g hg).symm

/-- Global extension of an affine is its contracted integral monoid algebra spectrum. -/
def affineComparison (A : PointedCommMonCat.{u}) :
    extension (PointedMonoidScheme.Scheme.affine A) ≅ PointedMonoidBaseExtension.affine A :=
  (extensionFunctor.mapIso (PointedMonoidScheme.Scheme.affine A).restrictTopIso).symm ≪≫
    presentationIso ⟨A, ⊤⟩ ≪≫ (PointedMonoidBaseExtension.affine A).topIso

/-- The global affine comparison identifies every extended open inclusion with
its contraction-defined ordinary open inclusion. -/
theorem affineComparison_open (A : PointedCommMonCat.{u}) (U : Opens (space A)) :
    map ((PointedMonoidScheme.Scheme.affine A).ofRestrict U) ≫ (affineComparison A).hom =
      (presentationIso ⟨A, U⟩).hom ≫ (openExtension A U).ι := by
  let f := OpenPresentation.inclusion A U ⊤ le_top
  have hf : f ≫ (PointedMonoidScheme.Scheme.affine A).restrictTopIso.hom =
      (PointedMonoidScheme.Scheme.affine A).ofRestrict U := OpenPresentation.inclusion_ι A U ⊤ le_top
  rw [← hf, map_comp]
  change (map f ≫ map (PointedMonoidScheme.Scheme.affine A).restrictTopIso.hom) ≫
    map (PointedMonoidScheme.Scheme.affine A).restrictTopIso.inv ≫
      presentationComparison ⟨A, ⊤⟩ ≫ (openExtension A ⊤).ι = _
  rw [Category.assoc, ← Category.assoc (map (PointedMonoidScheme.Scheme.affine A).restrictTopIso.hom),
    ← map_comp, Iso.hom_inv_id, map_id, Category.id_comp,
    ← Category.assoc, presentationComparison_natural, Category.assoc,
    OpenPresentation.map_inclusion_ι]
  rfl

namespace Double
variable (X : PointedMonoidScheme.Scheme.{u}) (U : Opens X)

/-- The ordinary gluing diagram is defined directly from the extended chart and
extended open inclusion, independently of the intrinsic doubled scheme. -/
def diagram : WidePushoutShape (ULift.{u} Bool) ⥤ AlgebraicGeometry.Scheme.{u} :=
  WidePushoutShape.wideSpan (extension (X.restrict U)) (fun _ => extension X)
    (fun _ => map (X.ofRestrict U))

instance diagram_map_isOpenImmersion {i j : WidePushoutShape (ULift.{u} Bool)} (f : i ⟶ j) :
    AlgebraicGeometry.IsOpenImmersion ((diagram X U).map f) := by
  cases f with
  | id i => change AlgebraicGeometry.IsOpenImmersion (𝟙 _); infer_instance
  | init j => change AlgebraicGeometry.IsOpenImmersion (map (X.ofRestrict U)); infer_instance

/-- The actual ordinary scheme formed by gluing two extended copies along the extended open. -/
def ordinary : AlgebraicGeometry.Scheme.{u} := colimit (diagram X U)

def ι (b : Bool) : extension X ⟶ ordinary X U := colimit.ι (diagram X U) (some ⟨b⟩)

@[simp] theorem overlap : map (X.ofRestrict U) ≫ ι X U false = map (X.ofRestrict U) ≫ ι X U true :=
  (colimit.w (diagram X U) (.init (⟨false⟩ : ULift.{u} Bool))).trans
    (colimit.w (diagram X U) (.init (⟨true⟩ : ULift.{u} Bool))).symm

/-- The extended intrinsic double charts give a cocone over the independent ordinary diagram. -/
def cocone : Cocone (diagram X U) :=
  WidePushoutShape.mkCocone (map (X.ofRestrict U) ≫ map (X.doubleι U false))
    (fun b => map (X.doubleι U b.down)) (fun b => by
      rcases b with ⟨b⟩
      cases b
      · rfl
      · exact (map_comp (X.ofRestrict U) (X.doubleι U true)).symm.trans
          ((congrArg map (X.double_overlap U).symm).trans (map_comp _ _)))

def comparison : ordinary X U ⟶ extension (X.double U) := colimit.desc (diagram X U) (cocone X U)

@[simp] theorem ι_comparison (b : Bool) : ι X U b ≫ comparison X U = map (X.doubleι U b) :=
  colimit.ι_desc _ _

/-- The two supplied intrinsic chart maps cover the double. -/
def cover : (extension (X.double U)).OpenCover :=
  mapOpenCover (fun _ : ULift.{u} Bool => X) (X.double U)
    (fun b => X.doubleι U b.down) (PointedMonoidScheme.Scheme.glueι_jointly_surjective
      (X.doubleData U) (fun _ => X.locallyAffine))

private theorem overlapRight_eq_left (a b : ULift.{u} Bool) :
    PointedMonoidScheme.Scheme.glueOverlapRight (X.doubleData U) (fun _ => X.locallyAffine) a b =
      PointedMonoidScheme.Scheme.glueOverlapLeft (X.doubleData U) (fun _ => X.locallyAffine) a b := by
  apply PointedMonoidScheme.Scheme.Hom.ext
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  cases a <;> cases b <;>
    exact Category.id_comp _

/-- The independent ordinary double charts agree on the actual pullbacks of the
extended intrinsic chart maps, via the supplied overlap comparison. -/
theorem compatible (a b : ULift.{u} Bool) :
    pullback.fst ((cover X U).f a) ((cover X U).f b) ≫ ι X U a.down =
      pullback.snd ((cover X U).f a) ((cover X U).f b) ≫ ι X U b.down := by
  apply (cancel_epi (glueOverlapIso (X.doubleData U) (fun _ => X.locallyAffine) a b).hom).mp
  change (glueOverlapIso (X.doubleData U) (fun _ => X.locallyAffine) a b).hom ≫
    pullback.fst (map (PointedMonoidScheme.Scheme.glueι (X.doubleData U) (fun _ => X.locallyAffine) a))
      (map (PointedMonoidScheme.Scheme.glueι (X.doubleData U) (fun _ => X.locallyAffine) b)) ≫ ι X U a.down =
    (glueOverlapIso (X.doubleData U) (fun _ => X.locallyAffine) a b).hom ≫
    pullback.snd (map (PointedMonoidScheme.Scheme.glueι (X.doubleData U) (fun _ => X.locallyAffine) a))
      (map (PointedMonoidScheme.Scheme.glueι (X.doubleData U) (fun _ => X.locallyAffine) b)) ≫ ι X U b.down
  rw [← Category.assoc, ← Category.assoc, glueOverlapIso_hom_fst, glueOverlapIso_hom_snd,
    overlapRight_eq_left]
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  cases a <;> cases b
  · rfl
  · exact overlap X U
  · exact (overlap X U).symm
  · rfl

/-- Descent through the actual two-chart cover constructs the inverse comparison. -/
def inverse : extension (X.double U) ⟶ ordinary X U :=
  (cover X U).glueMorphisms (fun b => ι X U b.down) (compatible X U)

@[simp] theorem chart_inverse (b : Bool) : map (X.doubleι U b) ≫ inverse X U = ι X U b :=
  (cover X U).ι_glueMorphisms _ _ ⟨b⟩

theorem inverse_comparison : inverse X U ≫ comparison X U = 𝟙 _ := by
  apply (cover X U).hom_ext
  intro b
  change map (X.doubleι U b.down) ≫ inverse X U ≫ comparison X U = map (X.doubleι U b.down) ≫ 𝟙 _
  rw [← Category.assoc, chart_inverse, ι_comparison, Category.comp_id]

theorem comparison_inverse : comparison X U ≫ inverse X U = 𝟙 _ := by
  apply colimit.hom_ext
  intro b
  cases b with
  | none =>
      have h := colimit.w (diagram X U) (WidePushoutShape.Hom.init (⟨false⟩ : ULift.{u} Bool))
      rw [← h]
      change (map (X.ofRestrict U) ≫ ι X U false) ≫ comparison X U ≫ inverse X U = (map (X.ofRestrict U) ≫ ι X U false) ≫ 𝟙 _
      rw [Category.assoc, ← Category.assoc (ι X U false), ι_comparison, chart_inverse, Category.comp_id]
  | some b =>
      change ι X U b.down ≫ comparison X U ≫ inverse X U = ι X U b.down ≫ 𝟙 _
      rw [← Category.assoc, ι_comparison, chart_inverse, Category.comp_id]

/-- The independent ordinary double is canonically isomorphic to extension of
the intrinsic double, with no affine-intersection hypothesis. -/
def comparisonIso : ordinary X U ≅ extension (X.double U) where
  hom := comparison X U
  inv := inverse X U
  hom_inv_id := comparison_inverse X U
  inv_hom_id := inverse_comparison X U

/-- The ring-coordinate diagram glues two contracted-ring spectra along the
contraction preimage of the intrinsic open, including nonaffine opens. -/
def ringDiagram (A : PointedCommMonCat.{u}) (V : Opens (space A)) :
    WidePushoutShape (ULift.{u} Bool) ⥤ AlgebraicGeometry.Scheme.{u} :=
  WidePushoutShape.wideSpan (openExtension A V).toScheme
    (fun _ => PointedMonoidBaseExtension.affine A) (fun _ => (openExtension A V).ι)

instance ringDiagram_map_isOpenImmersion (A : PointedCommMonCat.{u}) (V : Opens (space A))
    {i j : WidePushoutShape (ULift.{u} Bool)} (f : i ⟶ j) :
    AlgebraicGeometry.IsOpenImmersion ((ringDiagram A V).map f) := by
  cases f with
  | id i => change AlgebraicGeometry.IsOpenImmersion (𝟙 _); infer_instance
  | init j => change AlgebraicGeometry.IsOpenImmersion (openExtension A V).ι; infer_instance

/-- Component recovery respects the actual open inclusion, hence the entire diagram. -/
def ringDiagramIso (A : PointedCommMonCat.{u}) (V : Opens (space A)) :
    diagram (PointedMonoidScheme.Scheme.affine A) V ≅ ringDiagram A V :=
  NatIso.ofComponents (fun i => match i with
    | none => presentationIso ⟨A, V⟩
    | some _ => affineComparison A) (by
      intro i j f
      cases f with
      | id i => simp
      | init b => exact affineComparison_open A V)

/-- Ordinary ring-coordinate gluing recovers extension of the intrinsic double. -/
def ringComparisonIso (A : PointedCommMonCat.{u}) (V : Opens (space A)) :
    colimit (ringDiagram A V) ≅ extension ((PointedMonoidScheme.Scheme.affine A).double V) :=
  (HasColimit.isoOfNatIso (ringDiagramIso A V)).symm ≪≫
    comparisonIso (PointedMonoidScheme.Scheme.affine A) V

/-- The comparison sends each ordinary affine chart to its extended intrinsic chart. -/
theorem ringComparisonIso_chart (A : PointedCommMonCat.{u}) (V : Opens (space A)) (b : Bool) :
    colimit.ι (ringDiagram A V) (some ⟨b⟩) ≫ (ringComparisonIso A V).hom =
      (affineComparison A).inv ≫ map ((PointedMonoidScheme.Scheme.affine A).doubleι V b) := by
  change colimit.ι (ringDiagram A V) (some ⟨b⟩) ≫
    (HasColimit.isoOfNatIso (ringDiagramIso A V)).inv ≫ _ = _
  rw [← Category.assoc, HasColimit.ι_isoOfNatIso_inv, Category.assoc]
  exact congrArg ((affineComparison A).inv ≫ ·) (ι_comparison _ _ b)

end Double

end PointedMonoidAtlasExtension
