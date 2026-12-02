import SquareKit.SmoothManifoldOpenCover
import SquareKit.SmoothEtaleDescentGluing
import SquareKit.SmoothManifoldOpenGluing
import SquareKit.SmoothEtalePullbackModel

/-! The realization map from actual étale gluing, with all-stage local equations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothEtaleDescentGluing
open CategoryTheory ManifoldRealization SmoothManifoldAction
open scoped Manifold ContDiff
variable {n : ℕ} {B : Type} [TopologicalSpace B] [ChartedSpace (Space n) B]
  [IsManifold (modelWithCorners n) ∞ B]
  {J : Type} (U : J → TopologicalSpace.Opens B)
  (E : J → Type) [∀ i, TopologicalSpace (E i)] [∀ i, ChartedSpace (Space n) (E i)]
  [∀ i, IsManifold (modelWithCorners n) ∞ (E i)]
  (q : ∀ i, E i → U i)
  (hq : ∀ i, IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ (q i))
  {P : Sheaf SmoothOpenSite.topology Type} (π : P ⟶ object n B)
  (a : ∀ i, object n (E i) ⟶ P)
  (cartesian : ∀ i, IsPullback (a i) (map (q i) (hq i).contMDiff) π
    (map (Subtype.val : U i → B) contMDiff_subtype_val))

variable [∀ i, Mono (a i)]

abbrev inclusion (i : J) : E i → Total U E q hq π a cartesian :=
  (data U E q hq π a cartesian).toGlueData.ι i

theorem inclusion_projection (i : J) :
    (projection U E q hq π a cartesian) ∘ inclusion U E q hq π a cartesian i =
      baseProjection U E q i :=
  congrArg (fun f : TopCat.of (E i) ⟶ TopCat.of B => (f : E i → B))
    (SmoothEtaleGluing.inclusion_projection (data U E q hq π a cartesian)
      (localProjection U E q hq) (localProjection_compatible U E q hq π a cartesian) i)

theorem inclusion_smooth (i : J) :
    ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (inclusion U E q hq π a cartesian i) := by
  apply (sheets U E q hq π a cartesian).smooth_of_proj (N := E i) (inclusion U E q hq π a cartesian i)
    ((data U E q hq π a cartesian).toGlueData.ι i).hom.continuous
  rw [inclusion_projection]
  exact baseProjection_smooth U E q hq i

def imageOpen (i : J) : TopologicalSpace.Opens (Total U E q hq π a cartesian) :=
  ⟨Set.range (inclusion U E q hq π a cartesian i),
    (data U E q hq π a cartesian).ι_isOpenEmbedding i |>.isOpen_range⟩

def imageHomeomorph (i : J) : E i ≃ₜ imageOpen U E q hq π a cartesian i :=
  (data U E q hq π a cartesian).ι_isOpenEmbedding i |>.isEmbedding.toHomeomorph

theorem imageInverse_smooth (i : J) :
    ContMDiff (modelWithCorners n) (modelWithCorners n) ∞
      (imageHomeomorph U E q hq π a cartesian i).symm := by
  apply SmoothEtalePullback.smooth_of_etale_comp (baseProjection_etale U E q hq i) _
    (imageHomeomorph U E q hq π a cartesian i).symm.continuous
  have he : baseProjection U E q i ∘ (imageHomeomorph U E q hq π a cartesian i).symm =
      (projection U E q hq π a cartesian) ∘ Subtype.val := by
    funext x
    have h := congrArg Subtype.val ((imageHomeomorph U E q hq π a cartesian i).apply_symm_apply x)
    have hp := congrFun (inclusion_projection U E q hq π a cartesian i)
      ((imageHomeomorph U E q hq π a cartesian i).symm x)
    exact hp.symm.trans (congrArg (projection U E q hq π a cartesian) h)
  rw [he]
  exact (projection_etale U E q hq π a cartesian).contMDiff.comp contMDiff_subtype_val

def imageDiffeomorph (i : J) : Diffeomorph (modelWithCorners n) (modelWithCorners n)
    (E i) (imageOpen U E q hq π a cartesian i) ∞ where
  toEquiv := (imageHomeomorph U E q hq π a cartesian i).toEquiv
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (imageOpen U E q hq π a cartesian i) _).mp
    (inclusion_smooth U E q hq π a cartesian i)
  contMDiff_invFun := imageInverse_smooth U E q hq π a cartesian i

/-- Equality of smooth maps into the glued space gives the full overlap equation. -/
theorem localMaps_agree {k : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (Space k) W]
    [IsManifold (modelWithCorners k) ∞ W] (i j : J) (f : W → E i) (g : W → E j)
    (hf : ContMDiff (modelWithCorners k) (modelWithCorners n) ∞ f)
    (hg : ContMDiff (modelWithCorners k) (modelWithCorners n) ∞ g)
    (h : ∀ x, inclusion U E q hq π a cartesian i (f x) =
      inclusion U E q hq π a cartesian j (g x)) :
    map f hf ≫ a i = map g hg ≫ a j := by
  have hm (x : W) : f x ∈ overlap U E q hq i j := by
    obtain ⟨z,hz,_⟩ := ((data U E q hq π a cartesian).ι_eq_iff_rel i j (f x) (g x)).mp (h x)
    exact (show z.val = f x from hz) ▸ z.property
  let l : W → overlap U E q hq i j := fun x => ⟨f x,hm x⟩
  have hl : ContMDiff (modelWithCorners k) (modelWithCorners n) ∞ l :=
    (ContMDiff.subtypeVal_comp_iff (overlap U E q hq i j) _).mp hf
  have he : connector U E q hq π a cartesian i j ∘ l = g := by
    funext x
    obtain ⟨z,hz,ht⟩ := ((data U E q hq π a cartesian).ι_eq_iff_rel i j (f x) (g x)).mp (h x)
    have hz' : z = l x := Subtype.ext hz
    exact (congrArg (connector U E q hq π a cartesian i j) hz').symm.trans ht
  have ht := congrArg (fun b => map l hl ≫ b) (connectorSheaf_total U E q hq π a cartesian i j)
  have hfl : (Subtype.val : overlap U E q hq i j → E i) ∘ l = f := rfl
  simpa only [← Category.assoc, ← map_comp, he, hfl] using ht.symm

def imageMap (i : J) : object n (imageOpen U E q hq π a cartesian i) ⟶ P :=
  (diffeomorphIso (imageDiffeomorph U E q hq π a cartesian i)).inv ≫ a i

theorem image_cover (x : Total U E q hq π a cartesian) :
    ∃ i, x ∈ imageOpen U E q hq π a cartesian i := by
  obtain ⟨i,y,rfl⟩ := (data U E q hq π a cartesian).ι_jointly_surjective x
  exact ⟨i,y,rfl⟩

theorem image_matching : OpenGluing.Matching (imageOpen U E q hq π a cartesian)
    (imageMap U E q hq π a cartesian) := by
  intro i j
  let V := imageOpen U E q hq π a cartesian
  let ei := imageDiffeomorph U E q hq π a cartesian i
  let ej := imageDiffeomorph U E q hq π a cartesian j
  change map (OpenGluing.left V i j) _ ≫ (map ei.symm _ ≫ a i) =
    map (OpenGluing.right V i j) _ ≫ (map ej.symm _ ≫ a j)
  rw [← Category.assoc, ← Category.assoc, ← map_comp, ← map_comp]
  apply localMaps_agree U E q hq π a cartesian i j
  intro x
  exact (congrArg Subtype.val (ei.apply_symm_apply (OpenGluing.left V i j x))).trans
    (congrArg Subtype.val (ej.apply_symm_apply (OpenGluing.right V i j x))).symm

/-- The actual global map is descended in sheaves from the local total maps. -/
def comparison : object n (Total U E q hq π a cartesian) ⟶ P :=
  OpenGluing.descend (imageOpen U E q hq π a cartesian) (image_cover U E q hq π a cartesian)
    (imageMap U E q hq π a cartesian) (image_matching U E q hq π a cartesian)

theorem image_inclusion (i : J) :
    (diffeomorphIso (imageDiffeomorph U E q hq π a cartesian i)).hom ≫
      DisjointOpen.inclusion (imageOpen U E q hq π a cartesian) i =
      map (inclusion U E q hq π a cartesian i) (inclusion_smooth U E q hq π a cartesian i) := by
  change map (imageDiffeomorph U E q hq π a cartesian i) _ ≫ map Subtype.val _ = _
  rw [← map_comp]
  rfl

/-- The comparison recovers each original local arrow at every stage. -/
theorem inclusion_comparison (i : J) :
    map (inclusion U E q hq π a cartesian i) (inclusion_smooth U E q hq π a cartesian i) ≫
      comparison U E q hq π a cartesian = a i := by
  rw [← image_inclusion, Category.assoc]
  rw [comparison, OpenGluing.inclusion_descend]
  exact (diffeomorphIso (imageDiffeomorph U E q hq π a cartesian i)).hom_inv_id_assoc (a i)

theorem inclusion_hom_ext {F : Sheaf SmoothOpenSite.topology Type}
    (f g : object n (Total U E q hq π a cartesian) ⟶ F)
    (h : ∀ i, map (inclusion U E q hq π a cartesian i) (inclusion_smooth U E q hq π a cartesian i) ≫ f =
      map (inclusion U E q hq π a cartesian i) (inclusion_smooth U E q hq π a cartesian i) ≫ g) : f = g := by
  apply DisjointOpen.hom_ext (imageOpen U E q hq π a cartesian) (image_cover U E q hq π a cartesian) f g
  intro i
  apply (cancel_epi (diffeomorphIso (imageDiffeomorph U E q hq π a cartesian i)).hom).mp
  simpa only [← Category.assoc, image_inclusion] using h i

theorem comparison_projection : comparison U E q hq π a cartesian ≫ π =
    map (projection U E q hq π a cartesian) (projection_etale U E q hq π a cartesian).contMDiff := by
  apply inclusion_hom_ext U E q hq π a cartesian
  intro i
  rw [← Category.assoc, inclusion_comparison, (cartesian i).w, ← map_comp, ← map_comp]
  congr 1
  exact (inclusion_projection U E q hq π a cartesian i).symm

end SquareKit.SmoothEtaleDescentGluing
