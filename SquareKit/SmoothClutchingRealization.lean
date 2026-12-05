import SquareKit.SmoothDoubledOrigin
import SquareKit.SmoothManifoldDiffeomorph
import SquareKit.SmoothManifoldOpenGluing
import SquareKit.SmoothManifoldOpenCover
import SquareKit.SmoothManifoldPrincipalMaps
import SquareKit.SmoothClutchingAtlas

/-! The global clutching base is represented by the actual doubled-origin manifold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothClutchingRealization
open CategoryTheory CategoryTheory.Limits ManifoldRealization EuclideanOpen
open SmoothEtaleGluing.DoubledOrigin
open scoped Manifold ContDiff

abbrev Manifold := Total
def coordinate : Manifold → Space 1 := projection
def inclusion (i : Bool) : Space 1 → Manifold := data.toGlueData.ι i

theorem coordinate_inclusion (i : Bool) (x : Space 1) : coordinate (inclusion i x) = x :=
  congrArg (fun f : TopCat.of (Space 1) ⟶ TopCat.of (Space 1) => f x)
    (SmoothEtaleGluing.inclusion_projection data (fun _ => 𝟙 (TopCat.of (Space 1)))
      (by intro i j; ext x; rfl) i)

theorem coordinate_smooth : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞ coordinate :=
  sheets.smooth_proj

theorem inclusion_smooth (i : Bool) : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞ (inclusion i) := by
  apply sheets.smooth_of_proj (N := Space 1) (inclusion i) (data.toGlueData.ι i).hom.continuous
  rw [show (projection : Manifold → Space 1) ∘ inclusion i = id from funext (coordinate_inclusion i)]
  exact contMDiff_id

def chartOpen (i : Bool) : TopologicalSpace.Opens Manifold :=
  ⟨Set.range (inclusion i), (data.ι_isOpenEmbedding i).isOpen_range⟩

theorem charts_cover (x : Manifold) : ∃ i, x ∈ chartOpen i := by
  obtain ⟨i,y,hy⟩ := data.ι_jointly_surjective x
  exact ⟨i,y,hy⟩

def chartDiffeomorph (i : Bool) : Diffeomorph (modelWithCorners 1) (modelWithCorners 1)
    (Space 1) (chartOpen i) ∞ where
  toFun x := ⟨inclusion i x,x,rfl⟩
  invFun x := coordinate x.val
  left_inv := coordinate_inclusion i
  right_inv x := by
    apply Subtype.ext
    obtain ⟨y,hy⟩ := x.property
    change inclusion i (coordinate x.val) = x.val
    rw [← hy, coordinate_inclusion]
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (chartOpen i) _).mp (inclusion_smooth i)
  contMDiff_invFun := coordinate_smooth.comp contMDiff_subtype_val

def toFull (x : Space 1) : ordinaryOpen SmoothClutching.line := ⟨x,one_ne_zero⟩
theorem toFull_smooth : ContMDiff (modelWithCorners 1) (modelWithCorners 1) ∞ toFull :=
  (ContMDiff.subtypeVal_comp_iff (ordinaryOpen SmoothClutching.line) _).mp contMDiff_id

def lineIso : object 1 (Space 1) ≅ SmoothClutching.lineSheaf :=
  (show object 1 (Space 1) ≅ object 1 (ordinaryOpen SmoothClutching.line) from {
    hom := map toFull toFull_smooth
    inv := map Subtype.val contMDiff_subtype_val
    hom_inv_id := by rw [← map_comp]; exact map_id
    inv_hom_id := by
      rw [← map_comp]
      have he : toFull ∘ (Subtype.val : ordinaryOpen SmoothClutching.line → Space 1) = id :=
        funext (fun _ => Subtype.ext rfl)
      simpa only [he] using (map_id (M := ordinaryOpen SmoothClutching.line) (n := 1)) }) ≪≫
  principalIso SmoothClutching.line

/-- The punctured-line chart is the actual open-submanifold inclusion. -/
theorem punctured_inclusion :
    map (Subtype.val : ordinaryOpen SmoothClutching.punctured → Space 1) contMDiff_subtype_val ≫ lineIso.hom =
      (principalIso SmoothClutching.punctured).hom ≫ SmoothClutching.inclusion := by
  dsimp only [lineIso, Iso.trans_hom]
  rw [← Category.assoc, ← map_comp]
  exact principalIso_naturality (subInclusion SmoothClutching.line (SmoothAlgebra.generator 0))

theorem chart_agreement (i j : Bool) :
    SmoothClutching.inclusion ≫ SmoothClutching.Represented.chart i =
      SmoothClutching.inclusion ≫ SmoothClutching.Represented.chart j := by
  cases i <;> cases j
  · rfl
  · exact pushout.condition
  · exact pushout.condition.symm
  · rfl

/-- Equality of the actual geometric chart images forces the sheaf pushout equation. -/
theorem maps_agree {k : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (Space k) W]
    [IsManifold (modelWithCorners k) ∞ W] (i j : Bool) (f g : W → Space 1)
    (hf : ContMDiff (modelWithCorners k) (modelWithCorners 1) ∞ f)
    (hg : ContMDiff (modelWithCorners k) (modelWithCorners 1) ∞ g)
    (he : ∀ x, inclusion i (f x) = inclusion j (g x)) :
    map f hf ≫ lineIso.hom ≫ SmoothClutching.Represented.chart i =
      map g hg ≫ lineIso.hom ≫ SmoothClutching.Represented.chart j := by
  have hfg : f = g := funext (fun x => (coordinate_inclusion i (f x)).symm.trans
    ((congrArg coordinate (he x)).trans (coordinate_inclusion j (g x))))
  subst g
  by_cases hij : i = j
  · subst j; rfl
  have hn (x : W) : f x ≠ 0 := by
    obtain ⟨z,hz,_⟩ := (data.ι_eq_iff_rel i j (f x) (f x)).mp (he x)
    have hm : z.val ≠ 0 := by simpa [SmoothEtaleGluing.DoubledOrigin.overlap, hij] using z.property
    exact fun h0 => hm (hz.trans h0)
  let p : W → ordinaryOpen SmoothClutching.punctured := fun x => ⟨f x,by
    change (1 : ℝ) * (f x) 0 ≠ 0
    rw [one_mul]
    intro hx
    apply hn x
    funext t
    have ht : t = 0 := Subsingleton.elim _ _
    simpa only [ht, Pi.zero_apply] using hx⟩
  have hp : ContMDiff (modelWithCorners k) (modelWithCorners 1) ∞ p :=
    (ContMDiff.subtypeVal_comp_iff (ordinaryOpen SmoothClutching.punctured) _).mp hf
  have hm : map f hf ≫ lineIso.hom =
      map p hp ≫ (principalIso SmoothClutching.punctured).hom ≫ SmoothClutching.inclusion := by
    rw [← punctured_inclusion, ← Category.assoc, ← map_comp]
    rfl
  rw [← Category.assoc, ← Category.assoc, hm, Category.assoc, Category.assoc, chart_agreement i j]
  simp only [Category.assoc]

def localMap (i : Bool) : object 1 (chartOpen i) ⟶ SmoothClutching.base :=
  map (fun x : chartOpen i => coordinate x.val) (coordinate_smooth.comp contMDiff_subtype_val) ≫
    lineIso.hom ≫ SmoothClutching.Represented.chart i

theorem inclusion_coordinate (i : Bool) (x : chartOpen i) : inclusion i (coordinate x.val) = x.val :=
  congrArg Subtype.val ((chartDiffeomorph i).apply_symm_apply x)

theorem matching : OpenGluing.Matching chartOpen localMap := by
  intro i j
  dsimp only [localMap]
  simp only [← Category.assoc, ← map_comp]
  simp only [Category.assoc]
  apply maps_agree
  intro x
  exact (inclusion_coordinate i ⟨x.val,x.property.1⟩).trans
    (inclusion_coordinate j ⟨x.val,x.property.2⟩).symm

/-- Open-cover descent constructs the global map without assuming representability. -/
def toBase : object 1 Manifold ⟶ SmoothClutching.base :=
  OpenGluing.descend chartOpen charts_cover localMap matching

theorem chart_toBase (i : Bool) :
    map (inclusion i) (inclusion_smooth i) ≫ toBase = lineIso.hom ≫ SmoothClutching.Represented.chart i := by
  have hm : map (inclusion i) (inclusion_smooth i) =
      (diffeomorphIso (chartDiffeomorph i)).hom ≫ DisjointOpen.inclusion chartOpen i := by
    change map _ _ = map _ _ ≫ map _ _
    rw [← map_comp]
    rfl
  rw [hm, Category.assoc, toBase, OpenGluing.inclusion_descend]
  change map (chartDiffeomorph i) _ ≫
    (map (fun x : chartOpen i => coordinate x.val) _ ≫ _) = _
  rw [← Category.assoc, ← map_comp]
  have he : (fun x : chartOpen i => coordinate x.val) ∘ chartDiffeomorph i = id :=
    funext (coordinate_inclusion i)
  simp only [he, map_id, Category.id_comp]

theorem gluing_compatible :
    SmoothClutching.inclusion ≫ (lineIso.inv ≫ map (inclusion false) (inclusion_smooth false)) =
      SmoothClutching.inclusion ≫ (lineIso.inv ≫ map (inclusion true) (inclusion_smooth true)) := by
  apply (cancel_epi (principalIso SmoothClutching.punctured).hom).mp
  simp only [← Category.assoc]
  rw [← punctured_inclusion]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← map_comp, ← map_comp]
  congr 1
  funext x
  apply inclusions_agree
  intro hx
  have hn : (1 : ℝ) * x.val 0 ≠ 0 := x.property
  apply hn
  rw [hx]
  simp

/-- The inverse map is the actual sheaf pushout descendant of the two geometric charts. -/
def fromBase : SmoothClutching.base ⟶ object 1 Manifold :=
  pushout.desc (lineIso.inv ≫ map (inclusion false) (inclusion_smooth false))
    (lineIso.inv ≫ map (inclusion true) (inclusion_smooth true)) gluing_compatible

theorem chart_fromBase (i : Bool) : SmoothClutching.Represented.chart i ≫ fromBase =
    lineIso.inv ≫ map (inclusion i) (inclusion_smooth i) := by
  cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

theorem fromBase_toBase : fromBase ≫ toBase = 𝟙 SmoothClutching.base := by
  apply pushout.hom_ext
  · change SmoothClutching.Represented.chart false ≫ (fromBase ≫ toBase) = _
    rw [← Category.assoc, chart_fromBase, Category.assoc, chart_toBase, Iso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm
  · change SmoothClutching.Represented.chart true ≫ (fromBase ≫ toBase) = _
    rw [← Category.assoc, chart_fromBase, Category.assoc, chart_toBase, Iso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm

theorem toBase_fromBase : toBase ≫ fromBase = 𝟙 (object 1 Manifold) := by
  apply DisjointOpen.hom_ext chartOpen charts_cover
  intro i
  rw [Category.comp_id, ← Category.assoc, toBase, OpenGluing.inclusion_descend]
  change (map (fun x : chartOpen i => coordinate x.val) _ ≫
    lineIso.hom ≫ SmoothClutching.Represented.chart i) ≫ fromBase = _
  rw [Category.assoc, Category.assoc, chart_fromBase, Iso.hom_inv_id_assoc, ← map_comp]
  change map (fun x : chartOpen i => inclusion i (coordinate x.val)) _ = map Subtype.val _
  have he : (fun x : chartOpen i => inclusion i (coordinate x.val)) = Subtype.val :=
    funext (inclusion_coordinate i)
  simp only [he]

/-- The represented sheaf identification is derived from the two genuine open charts. -/
def baseIso : object 1 Manifold ≅ SmoothClutching.base where
  hom := toBase
  inv := fromBase
  hom_inv_id := toBase_fromBase
  inv_hom_id := fromBase_toBase

@[reassoc] theorem chart_baseIso (i : Bool) :
    map (inclusion i) (inclusion_smooth i) ≫ baseIso.hom =
      lineIso.hom ≫ SmoothClutching.Represented.chart i := chart_toBase i

theorem not_hausdorff : ¬ T2Space Manifold := not_t2Space

end SquareKit.SmoothClutchingRealization
