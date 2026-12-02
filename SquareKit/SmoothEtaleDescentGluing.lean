import SquareKit.SmoothManifoldSheafPoints
import SquareKit.SmoothEtaleGluing
import SquareKit.SmoothManifoldOpenPullback
import SquareKit.SmoothManifoldIsoReconstruction
import SquareKit.SmoothManifoldAction
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! Glue varying étale local models of one sheaf along derived overlap maps. -/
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

def baseProjection (i : J) : E i → B := Subtype.val ∘ q i

include hq in
omit [IsManifold (modelWithCorners n) ∞ B] [∀ i, IsManifold (modelWithCorners n) ∞ (E i)] in
theorem baseProjection_smooth (i : J) :
    ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (baseProjection U E q i) :=
  contMDiff_subtype_val.comp (hq i).contMDiff

def overlap (i j : J) : TopologicalSpace.Opens (E i) :=
  OpenPullback.domain (baseProjection U E q i) (baseProjection_smooth U E q hq i) (U j)

def overlapBase (i j : J) : overlap U E q hq i j → U j :=
  OpenPullback.restricted (baseProjection U E q i) (baseProjection_smooth U E q hq i) (U j)

omit [IsManifold (modelWithCorners n) ∞ B] [∀ (i : J), IsManifold (modelWithCorners n) ∞ (E i)] in
theorem overlapBase_smooth (i j : J) :
    ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (overlapBase U E q hq i j) :=
  OpenPullback.restricted_smooth _ _ _

include cartesian in
theorem overlap_square (i j : J) :
    (map (Subtype.val : overlap U E q hq i j → E i) contMDiff_subtype_val ≫ a i) ≫ π =
      map (overlapBase U E q hq i j) (overlapBase_smooth U E q hq i j) ≫
        map (Subtype.val : U j → B) contMDiff_subtype_val := by
  rw [Category.assoc, (cartesian i).w, ← Category.assoc, ← map_comp, ← map_comp, ← map_comp]
  rfl

/-- The second local total is reached by the original sheaf pullback square. -/
def connectorSheaf (i j : J) : object n (overlap U E q hq i j) ⟶ object n (E j) :=
  (cartesian j).lift
    (map (Subtype.val : overlap U E q hq i j → E i) contMDiff_subtype_val ≫ a i)
    (map (overlapBase U E q hq i j) (overlapBase_smooth U E q hq i j))
    (overlap_square U E q hq π a cartesian i j)

def connector (i j : J) : overlap U E q hq i j → E j :=
  reconstruct (connectorSheaf U E q hq π a cartesian i j)

theorem connector_smooth (i j : J) :
    ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (connector U E q hq π a cartesian i j) :=
  reconstruct_smooth _

theorem connectorSheaf_total (i j : J) :
    map (connector U E q hq π a cartesian i j) (connector_smooth U E q hq π a cartesian i j) ≫ a j =
      map (Subtype.val : overlap U E q hq i j → E i) contMDiff_subtype_val ≫ a i := by
  change map (reconstruct (connectorSheaf U E q hq π a cartesian i j)) (reconstruct_smooth _) ≫ _ = _
  rw [map_reconstruct]
  exact (cartesian j).lift_fst _ _ _

theorem connector_projection (i j : J) :
    q j ∘ connector U E q hq π a cartesian i j = overlapBase U E q hq i j := by
  apply map_injective ((hq j).contMDiff.comp (connector_smooth U E q hq π a cartesian i j))
    (overlapBase_smooth U E q hq i j)
  rw [map_comp (connector U E q hq π a cartesian i j) (q j)
    (connector_smooth U E q hq π a cartesian i j) (hq j).contMDiff]
  change map (reconstruct (connectorSheaf U E q hq π a cartesian i j)) (reconstruct_smooth _) ≫ _ = _
  rw [map_reconstruct]
  exact (cartesian j).lift_snd _ _ _

theorem connector_base (i j : J) (x : overlap U E q hq i j) :
    baseProjection U E q j (connector U E q hq π a cartesian i j x) =
      baseProjection U E q i x.val :=
  congrArg Subtype.val (congrFun (connector_projection U E q hq π a cartesian i j) x)

theorem connector_label (i j : J) (x : overlap U E q hq i j) :
    realLabel (a j) (connector U E q hq π a cartesian i j x) = realLabel (a i) x.val := by
  have he := congrArg (fun f => realLabel f x) (connectorSheaf_total U E q hq π a cartesian i j)
  simpa only [realLabel_map] using he

def transition (i j : J) : overlap U E q hq i j → overlap U E q hq j i :=
  fun x => ⟨connector U E q hq π a cartesian i j x, by
    change baseProjection U E q j _ ∈ U i
    rw [connector_base]
    exact (q i x.val).property⟩

theorem transition_smooth (i j : J) :
    ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (transition U E q hq π a cartesian i j) :=
  (ContMDiff.subtypeVal_comp_iff (overlap U E q hq j i) _).mp
    (connector_smooth U E q hq π a cartesian i j)

variable [∀ i, Mono (a i)]

/-- The gluing laws follow from the common sheaf labels and the cartesian squares. -/
def core : TopCat.GlueData.MkCore.{0} where
  J := J
  U i := TopCat.of (E i)
  V i j := overlap U E q hq i j
  t i j := TopCat.ofHom ⟨transition U E q hq π a cartesian i j,
    (transition_smooth U E q hq π a cartesian i j).continuous⟩
  V_id i := by
    ext x
    exact iff_of_true (q i x).property (Set.mem_univ x)
  t_id i := by
    funext x
    apply Subtype.ext
    apply realLabel_injective (a i)
    exact connector_label U E q hq π a cartesian i i x
  t_inter := by
    intro i j k x hx
    change baseProjection U E q j (connector U E q hq π a cartesian i j x) ∈ U k
    rw [connector_base]
    exact hx
  cocycle := by
    intro i j k x hx
    apply realLabel_injective (a k)
    exact (connector_label U E q hq π a cartesian j k _).trans
      ((connector_label U E q hq π a cartesian i j x).trans
        (connector_label U E q hq π a cartesian i k ⟨x.val,hx⟩).symm)

def data : TopCat.GlueData.{0} := TopCat.GlueData.mk' (core U E q hq π a cartesian)

def localProjection (i : J) : TopCat.of (E i) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨baseProjection U E q i, (baseProjection_smooth U E q hq i).continuous⟩

theorem localProjection_compatible (i j : J) :
    (data U E q hq π a cartesian).f i j ≫ localProjection U E q hq i =
      (data U E q hq π a cartesian).t i j ≫
        (data U E q hq π a cartesian).f j i ≫ localProjection U E q hq j := by
  ext x
  exact (connector_base U E q hq π a cartesian i j x).symm

include hq in
omit [IsManifold (modelWithCorners n) ∞ B] [∀ (i : J), IsManifold (modelWithCorners n) ∞ (E i)] in
theorem baseProjection_etale (i : J) :
    IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ (baseProjection U E q i) := by
  intro x
  exact (hq i x).comp (modelWithCorners n) B (open_inclusion_etale (U i) (q i x))

abbrev Total := (data U E q hq π a cartesian).toGlueData.glued

def projection : Total U E q hq π a cartesian ⟶ TopCat.of B :=
  SmoothEtaleGluing.projection (data U E q hq π a cartesian) (localProjection U E q hq)
    (localProjection_compatible U E q hq π a cartesian)

def sheets : SmoothLocalHomeomorph.ProjectionSheets (projection U E q hq π a cartesian) :=
  SmoothEtaleGluing.projectionSheets (data U E q hq π a cartesian) (localProjection U E q hq)
    (localProjection_compatible U E q hq π a cartesian)
    (fun i => (baseProjection_etale U E q hq i).isLocalHomeomorph)

instance totalCharts : ChartedSpace (Space n) (Total U E q hq π a cartesian) :=
  (sheets U E q hq π a cartesian).chartedSpace

instance totalManifold : IsManifold (modelWithCorners n) ∞ (Total U E q hq π a cartesian) :=
  (sheets U E q hq π a cartesian).isManifold

theorem projection_etale : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞
    (projection U E q hq π a cartesian) :=
  (sheets U E q hq π a cartesian).localDiffeomorph

end SquareKit.SmoothEtaleDescentGluing
