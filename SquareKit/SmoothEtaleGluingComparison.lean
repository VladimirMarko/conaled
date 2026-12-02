import SquareKit.SmoothEtaleGluingRealization
import SquareKit.SheafActionQuotientDescent

/-! The global all-stage comparison for cartesian étale local models. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothEtaleDescentGluing
open CategoryTheory CategoryTheory.Limits Opposite ManifoldRealization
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

include cartesian in
omit [∀ (i : J), Mono (a i)] in
theorem localModels_cover (cover : ∀ b : B, ∃ i, b ∈ U i) :
    SheafFamilyCover.JointlyLocallySurjective a := by
  intro V x
  apply SmoothOpenSite.topology.superset_covering _
    (openCover_jointlyLocallySurjective U cover (π.hom.app _ x))
  intro W f hf
  obtain ⟨i,b,hb⟩ := hf
  obtain ⟨z,hz,_⟩ := Types.exists_of_isPullback
    (SheafImage.sections_isPullback (cartesian i) (op W)) (P.obj.map f.op x) b
    ((NatTrans.naturality_apply π.hom f.op x).trans hb.symm)
  exact ⟨i,z,hz⟩

def localCover : SheafCoproductLocal.total (fun i => object n (E i)) ⟶ P :=
  SheafCoproductLocal.desc _ a

include cartesian in
omit [∀ (i : J), Mono (a i)] in
theorem localCover_surjective (cover : ∀ b : B, ∃ i, b ∈ U i) :
    Presheaf.IsLocallySurjective SmoothOpenSite.topology (localCover E a).hom :=
  SheafCoproductLocal.isLocallySurjective_desc _ a
    (fun _ x => localModels_cover U E q hq π a cartesian cover x)

/-- The actual topological overlap equality is interpreted as an all-stage equality. -/
theorem overlap_inclusion (i j : J) :
    map (Subtype.val : overlap U E q hq i j → E i) contMDiff_subtype_val ≫
      map (inclusion U E q hq π a cartesian i) (inclusion_smooth U E q hq π a cartesian i) =
    connectorSheaf U E q hq π a cartesian i j ≫
      map (inclusion U E q hq π a cartesian j) (inclusion_smooth U E q hq π a cartesian j) := by
  rw [← map_reconstruct (connectorSheaf U E q hq π a cartesian i j), ← map_comp, ← map_comp]
  congr 1
  funext x
  exact ((data U E q hq π a cartesian).ι_eq_iff_rel i j x.val
    (connector U E q hq π a cartesian i j x)).mpr ⟨x,rfl,rfl⟩

theorem inclusion_fiber_constant (W : SmoothPresentationSite.Site) (i j : J)
    (x : (object n (E i)).obj.obj (op W)) (y : (object n (E j)).obj.obj (op W))
    (h : (a i).hom.app (op W) x = (a j).hom.app (op W) y) :
    (map (inclusion U E q hq π a cartesian i) (inclusion_smooth U E q hq π a cartesian i)).hom.app (op W) x =
    (map (inclusion U E q hq π a cartesian j) (inclusion_smooth U E q hq π a cartesian j)).hom.app (op W) y := by
  have hi : map (baseProjection U E q i) (baseProjection_smooth U E q hq i) = a i ≫ π := by
    change map (Subtype.val ∘ q i) (contMDiff_subtype_val.comp (hq i).contMDiff) = _
    rw [map_comp (q i) (Subtype.val : U i → B) (hq i).contMDiff contMDiff_subtype_val]
    exact (cartesian i).w.symm
  have hj := congrArg (fun t => t.hom.app (op W) y) (cartesian j).w
  have hb : (map (baseProjection U E q i) (baseProjection_smooth U E q hq i)).hom.app (op W) x =
      (map (Subtype.val : U j → B) contMDiff_subtype_val).hom.app (op W)
        ((map (q j) (hq j).contMDiff).hom.app (op W) y) := by
    rw [hi]
    exact (congrArg (π.hom.app (op W)) h).trans hj
  obtain ⟨z,hzx,_⟩ := Types.exists_of_isPullback
    (SheafImage.sections_isPullback
      (OpenPullback.isPullback (baseProjection U E q i) (baseProjection_smooth U E q hq i) (U j)) (op W))
    x ((map (q j) (hq j).contMDiff).hom.app (op W) y) hb
  have hc : (connectorSheaf U E q hq π a cartesian i j).hom.app (op W) z = y := by
    apply (CategoryTheory.mono_iff_injective ((a j).hom.app (op W))).mp inferInstance
    have ht := congrArg (fun t => t.hom.app (op W) z) ((cartesian j).lift_fst
      (map (Subtype.val : overlap U E q hq i j → E i) contMDiff_subtype_val ≫ a i)
      (map (overlapBase U E q hq i j) (overlapBase_smooth U E q hq i j))
      (overlap_square U E q hq π a cartesian i j))
    exact ht.trans ((congrArg ((a i).hom.app (op W)) hzx).trans h)
  have ht := congrArg (fun t => t.hom.app (op W) z) (overlap_inclusion U E q hq π a cartesian i j)
  have hx : (map (Subtype.val : overlap U E q hq i j → E i) contMDiff_subtype_val).hom.app (op W) z = x := hzx
  simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, types_comp_apply, hx, hc] using ht

def gluedCover : SheafCoproductLocal.total (fun i => object n (E i)) ⟶
    object n (Total U E q hq π a cartesian) :=
  SheafCoproductLocal.desc _ (fun i => map (inclusion U E q hq π a cartesian i)
    (inclusion_smooth U E q hq π a cartesian i))

theorem covers_fiber_constant (W : SmoothPresentationSite.Siteᵒᵖ)
    (x y : (SheafCoproductLocal.total (fun i => object n (E i))).obj.obj W)
    (h : (localCover E a).hom.app W x = (localCover E a).hom.app W y) :
    (gluedCover U E q hq π a cartesian).hom.app W x =
      (gluedCover U E q hq π a cartesian).hom.app W y :=
  SheafCoproductLocal.desc_fiber_constant _ a
    (fun i => map (inclusion U E q hq π a cartesian i) (inclusion_smooth U E q hq π a cartesian i))
    (inclusion_fiber_constant U E q hq π a cartesian) W.unop x y h

def comparisonInverse (cover : ∀ b : B, ∃ i, b ∈ U i) : P ⟶ object n (Total U E q hq π a cartesian) := by
  letI := localCover_surjective U E q hq π a cartesian cover
  exact SheafActionQuotient.Descent.descendMap (localCover E a) (gluedCover U E q hq π a cartesian)
    (covers_fiber_constant U E q hq π a cartesian)

theorem comparisonInverse_fac (cover : ∀ b : B, ∃ i, b ∈ U i) :
    localCover E a ≫ comparisonInverse U E q hq π a cartesian cover = gluedCover U E q hq π a cartesian := by
  let := localCover_surjective U E q hq π a cartesian cover
  exact SheafActionQuotient.Descent.descendMap_fac (localCover E a) (gluedCover U E q hq π a cartesian)
    (covers_fiber_constant U E q hq π a cartesian)

theorem local_comparisonInverse (cover : ∀ b : B, ∃ i, b ∈ U i) (i : J) :
    a i ≫ comparisonInverse U E q hq π a cartesian cover =
      map (inclusion U E q hq π a cartesian i) (inclusion_smooth U E q hq π a cartesian i) := by
  have h := congrArg (fun t => SheafCoproductLocal.inclusion (fun i => object n (E i)) i ≫ t)
    (comparisonInverse_fac U E q hq π a cartesian cover)
  simpa only [localCover, gluedCover, ← Category.assoc, SheafCoproductLocal.inclusion_desc] using h

/-- An open-cover family of cartesian local models represents the whole sheaf. -/
def comparisonIso (cover : ∀ b : B, ∃ i, b ∈ U i) : object n (Total U E q hq π a cartesian) ≅ P where
  hom := comparison U E q hq π a cartesian
  inv := comparisonInverse U E q hq π a cartesian cover
  hom_inv_id := by
    apply inclusion_hom_ext U E q hq π a cartesian
    intro i
    rw [← Category.assoc, inclusion_comparison, local_comparisonInverse, Category.comp_id]
  inv_hom_id := by
    let := localCover_surjective U E q hq π a cartesian cover
    apply (cancel_epi (localCover E a)).mp
    apply colimit.hom_ext
    intro i
    change SheafCoproductLocal.inclusion (fun i => object n (E i)) i.as ≫
      (localCover E a ≫ (comparisonInverse U E q hq π a cartesian cover ≫ comparison U E q hq π a cartesian)) =
      SheafCoproductLocal.inclusion (fun i => object n (E i)) i.as ≫ (localCover E a ≫ 𝟙 P)
    rw [← Category.assoc, ← Category.assoc, localCover, SheafCoproductLocal.inclusion_desc,
      local_comparisonInverse, inclusion_comparison, Category.comp_id,
      SheafCoproductLocal.inclusion_desc]

end SquareKit.SmoothEtaleDescentGluing
