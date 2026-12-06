import Applications.Geometry.BandOpenImmersion
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Gluing intrinsic band spaces

Native band-sheaf gluing supplies the sheaf and null-preserving descent maps.
The enrichment comparison retains the native monoid stalks, where locality
of those maps is checked on the jointly surjective chart family.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open PointedMonoidSpectrum PointedMonoidSheaf
open PointedMonoidAlgebra Applications.Matroid.Coefficients
universe u
namespace BandSpace

/-- Native band sheaf gluing, with its derived local null enrichment. -/
def glue (D : SheafedSpace.GlueData BandCat.{u}) : Space.{u} :=
  Space.ofBand D.toGlueData.glued

/-- The supplied chart, viewed through the band-sheaf/enrichment comparison. -/
def glueChart (D : SheafedSpace.GlueData BandCat.{u}) (i : D.J) : Space.{u} :=
  Space.ofBand (D.U i)

/-- Chart inclusions are intrinsic local maps and enriched open immersions. -/
def glueι (D : SheafedSpace.GlueData BandCat.{u}) (i : D.J) : glueChart D i ⟶ glue D :=
  ofNativeOpen (D.toGlueData.ι i)

instance glueι_open (D : SheafedSpace.GlueData BandCat.{u}) (i : D.J) :
    IsOpenImmersion (glueι D i) := ofNativeOpen_open _

/-- Every point of the glued space is represented in a chart. -/
theorem glueι_jointly_surjective (D : SheafedSpace.GlueData BandCat.{u}) (x : (glue D).toMonoid) :
    ∃ (i : D.J) (y : (glueChart D i).toMonoid), (glueι D i).hom.hom.base y = x :=
  D.ι_jointly_surjective x

/-- Compatible intrinsic local maps descend through native band-sheaf gluing. -/
def glueDesc (D : SheafedSpace.GlueData BandCat.{u}) {X : Space.{u}}
    (f : ∀ i, glueChart D i ⟶ X)
    (h : ∀ i j, D.f i j ≫ toBand.map (f i) = D.t i j ≫ D.f j i ≫ toBand.map (f j)) :
    glue D ⟶ X := by
  let m : Map (glue D).enrichment X.enrichment := Map.ofBand
    (Multicoequalizer.desc D.toGlueData.diagram (toBand.obj X)
      (fun i => toBand.map (f i)) (fun ij => h ij.1 ij.2))
  refine { m with isLocal := ?_ }
  apply PointedMonoidScheme.isLocal_of_cover m.hom
    (fun i => (glueChart D i).toMonoid) (fun i => (glueι D i).hom) (glueι_jointly_surjective D)
  intro i
  have he := Multicoequalizer.π_desc D.toGlueData.diagram (toBand.obj X)
    (fun i => toBand.map (f i)) (fun ij => h ij.1 ij.2) i
  have he' := congrArg (fun k => (Map.ofBand (E := (glueChart D i).enrichment)
    (D := X.enrichment) k).hom) he
  change (glueι D i).hom ≫ m.hom = (f i).hom at he'
  rw [he']
  exact (f i).isLocal

@[simp] theorem glueι_desc (D : SheafedSpace.GlueData BandCat.{u}) {X : Space.{u}}
    (f : ∀ i, glueChart D i ⟶ X)
    (h : ∀ i j, D.f i j ≫ toBand.map (f i) = D.t i j ≫ D.f j i ≫ toBand.map (f j))
    (i : D.J) : glueι D i ≫ glueDesc D f h = f i := by
  apply toBand.map_injective
  exact Multicoequalizer.π_desc D.toGlueData.diagram (toBand.obj X)
    (fun i => toBand.map (f i)) (fun ij => h ij.1 ij.2) i

/-- Agreement on charts determines an intrinsic morphism from the glued space. -/
theorem glue_hom_ext (D : SheafedSpace.GlueData BandCat.{u}) {X : Space.{u}}
    (f g : glue D ⟶ X) (h : ∀ i, glueι D i ≫ f = glueι D i ≫ g) : f = g := by
  apply toBand.map_injective
  apply Multicoequalizer.hom_ext D.toGlueData.diagram
  intro i
  exact congrArg (fun k => toBand.map k) (h i)

/-- The supplied overlap object with its intrinsic band enrichment. -/
def glueOverlap (D : SheafedSpace.GlueData BandCat.{u}) (i j : D.J) : Space.{u} :=
  Space.ofBand (D.V (i,j))

/-- The first overlap inclusion. -/
def glueOverlapLeft (D : SheafedSpace.GlueData BandCat.{u}) (i j : D.J) :
    glueOverlap D i j ⟶ glueChart D i := ofNativeOpen (D.f i j)

/-- The second overlap inclusion includes the transition isomorphism. -/
def glueOverlapRight (D : SheafedSpace.GlueData BandCat.{u}) (i j : D.J) :
    glueOverlap D i j ⟶ glueChart D j := ofNativeOpen (D.t i j ≫ D.f j i)

/-- Pairwise chart intersections form the actual intrinsic pullback cone. -/
def gluePullbackCone (D : SheafedSpace.GlueData BandCat.{u}) (i j : D.J) :
    PullbackCone (glueι D i) (glueι D j) :=
  PullbackCone.mk (glueOverlapLeft D i j) (glueOverlapRight D i j) (by
    apply toBand.map_injective
    exact (D.toGlueData.glue_condition i j).symm.trans (Category.assoc _ _ _).symm)

/-- The native overlap universal arrow is null-preserving, and locality
cancels through its open-immersion leg. -/
def gluePullbackIsLimit (D : SheafedSpace.GlueData BandCat.{u}) (i j : D.J) :
    IsLimit (gluePullbackCone D i j) := by
  apply PullbackCone.isLimitAux'
  intro s
  let ns : PullbackCone (D.toGlueData.ι i) (D.toGlueData.ι j) :=
    PullbackCone.mk (toBand.map s.fst) (toBand.map s.snd) (congrArg (fun k => toBand.map k) s.condition)
  let hl := D.vPullbackConeIsLimit i j
  let l : Map s.pt.enrichment (glueOverlap D i j).enrichment := Map.ofBand (hl.lift ns)
  have hleft : l.toBand ≫ D.f i j = toBand.map s.fst := hl.fac ns WalkingCospan.left
  have hright : l.toBand ≫ (D.t i j ≫ D.f j i) = toBand.map s.snd := hl.fac ns WalkingCospan.right
  have hlocal : PointedMonoidScheme.IsLocal l.hom := by
    let g := (glueOverlapLeft D i j).toMap
    let : SheafedSpace.IsOpenImmersion g.toBand := D.f_open i j
    let : SheafedSpace.IsOpenImmersion g.hom := underlying_open g
    apply PointedMonoidScheme.isLocal_of_comp_open l.hom g.hom
    have he := congrArg (fun k => (Map.ofBand (E := s.pt.enrichment)
      (D := (glueChart D i).enrichment) k).hom) hleft
    change l.hom ≫ g.hom = s.fst.hom at he
    rw [he]
    exact s.fst.isLocal
  let m : s.pt ⟶ glueOverlap D i j := { l with isLocal := hlocal }
  refine ⟨m, toBand.map_injective hleft, toBand.map_injective hright, ?_⟩
  intro n hn₁ hn₂
  apply toBand.map_injective
  apply PullbackCone.IsLimit.hom_ext hl
  · exact (congrArg (fun k => toBand.map k) hn₁).trans hleft.symm
  · exact (congrArg (fun k => toBand.map k) hn₂).trans hright.symm

/-- Local affineness asks for actual enriched open charts, without choosing an atlas. -/
def LocallyAffine (X : Space.{u}) : Prop :=
  ∀ x : X.toMonoid, ∃ (B : BandCat.{u}) (f : BandScheme.affine B ⟶ X),
    IsOpenImmersion f ∧ x ∈ Set.range f.hom.hom.base

/-- Every affine band space supplies its own open chart. -/
theorem locallyAffine_affine (B : BandCat.{u}) : LocallyAffine (BandScheme.affine B) := by
  intro x
  refine ⟨B, 𝟙 _, ?_, x, rfl⟩
  change SheafedSpace.IsOpenImmersion (𝟙 _)
  infer_instance

/-- Principal localizations refine an open neighborhood in an affine band chart. -/
theorem LocallyAffine.of_openImmersion {X Y : Space.{u}} (f : X ⟶ Y)
    [hf : IsOpenImmersion f] (hY : LocallyAffine Y) : LocallyAffine X := by
  intro x
  obtain ⟨B, g, hg, p, hp⟩ := hY (f.hom.hom.base x)
  let := hg
  let V : Set (Prime B) := g.hom.hom.base ⁻¹' Set.range f.hom.hom.base
  have hV : IsOpen V := hf.base_open.isOpen_range.preimage g.hom.hom.base.hom.continuous
  have hpV : p ∈ V := ⟨x, hp.symm⟩
  obtain ⟨W, ⟨a, rfl⟩, ha, hsub⟩ := basicOpen_basis.exists_subset_of_mem_open hpV hV
  let k := BandScheme.specMap (BandLocalization.unit (Submonoid.powers a)) ≫ g
  have hk : Set.range k.hom.hom.base ⊆ Set.range f.hom.hom.base := by
    rintro _ ⟨q, rfl⟩
    apply hsub
    rw [← PointedMonoidScheme.principal_range a]
    exact ⟨q, rfl⟩
  let q := (principalHomeomorph a).symm ⟨p, ha⟩
  have hq : (BandScheme.specMap (BandLocalization.unit (Submonoid.powers a))).hom.hom.base q = p :=
    congrArg Subtype.val ((principalHomeomorph a).apply_symm_apply ⟨p, ha⟩)
  refine ⟨BandCat.of (BandLocalization.Carrier (Submonoid.powers a)), liftOpen f k hk,
    inferInstance, q, ?_⟩
  apply hf.base_open.injective
  have he := congrArg (fun h : _ ⟶ Y => h.hom.hom.base q) (liftOpen_fac f k hk)
  exact he.trans ((congrArg g.hom.hom.base hq).trans hp)

/-- Gluing locally affine charts preserves local affineness. -/
theorem LocallyAffine.glued (D : SheafedSpace.GlueData BandCat.{u})
    (hU : ∀ i, LocallyAffine (glueChart D i)) : LocallyAffine (glue D) := by
  intro x
  obtain ⟨i, y, rfl⟩ := glueι_jointly_surjective D x
  obtain ⟨B, f, hf, p, hp⟩ := hU i y
  let := hf
  exact ⟨B, f ≫ glueι D i, inferInstance, p, congrArg (glueι D i).hom.hom.base hp⟩

/-- A band scheme is an intrinsically locally affine enriched space. -/
structure Scheme where
  space : Space.{u}
  locallyAffine : LocallyAffine space

namespace Scheme
instance : Category Scheme.{u} where
  Hom X Y := X.space ⟶ Y.space
  id X := 𝟙 X.space
  comp f g := f ≫ g
  id_comp := Category.id_comp
  comp_id := Category.comp_id
  assoc := Category.assoc

/-- Scheme morphisms are the intrinsic local, null-preserving space morphisms. -/
def forget : Scheme.{u} ⥤ Space.{u} where
  obj X := X.space
  map f := f

instance : forget.Faithful where
  map_injective h := h

/-- The scheme obtained by native gluing of locally affine band charts. -/
def glued (D : SheafedSpace.GlueData BandCat.{u})
    (hU : ∀ i, LocallyAffine (glueChart D i)) : Scheme.{u} :=
  ⟨glue D, LocallyAffine.glued D hU⟩
end Scheme

end BandSpace

/-! Open-cover morphism gluing retains band homomorphisms throughout.
The sectionwise construction derives locality from the original chart maps. -/

namespace BandSpace
variable (X : Space.{u}) (T : BandCat.{u})
def sectionHomSheaf : TopCat.Sheaf (Type u) X.toMonoid where
  obj := X.enrichment.presheaf ⋙ coyoneda.obj (op T)
  property := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections _).mpr
    intro ι U
    exact ⟨isLimitOfPreserves (coyoneda.obj (op T))
      ((TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections _).mp X.enrichment.isSheaf U).some⟩

variable {X T} {ι : Type u} (U : ι → Opens X.toMonoid) (V : Opens X.toMonoid)
    (h : ∀ i, U i ≤ V) (cover : V ≤ iSup U)
    (f : ∀ i, T ⟶ X.enrichment.obj (U i))
    (hf : ∀ i j, f i ≫ X.enrichment.presheaf.map (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)).op =
      f j ≫ X.enrichment.presheaf.map (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)).op)
include cover hf in
theorem existsUnique_sectionHom :
    ∃! g : T ⟶ X.enrichment.obj V,
      ∀ i, g ≫ X.enrichment.presheaf.map (homOfLE (h i)).op = f i :=
  by
    let sf : ∀ i, (sectionHomSheaf X T).obj.obj (op (U i)) := fun i => f i
    have hc : TopCat.Presheaf.IsCompatible (sectionHomSheaf X T).obj U sf := by
      intro i j
      exact hf i j
    have hg := (sectionHomSheaf X T).existsUnique_gluing' U V (fun i => homOfLE (h i)) cover sf hc
    exact hg
end BandSpace
namespace BandSpace
variable (X : Space.{u})
def openRestrict (U : Opens X.toMonoid) : Space.{u} := restrict X U.isOpenEmbedding
def openInclusion (U : Opens X.toMonoid) : openRestrict X U ⟶ X := ofRestrict X U.isOpenEmbedding
instance openInclusion_isOpen (U : Opens X.toMonoid) : IsOpenImmersion (openInclusion X U) :=
  ofRestrict_open X U.isOpenEmbedding

def openRestrictionMap {U V : Opens X.toMonoid} (h : U ≤ V) : openRestrict X U ⟶ openRestrict X V :=
  liftOpen (openInclusion X V) (openInclusion X U) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x.val, h x.property⟩, rfl⟩)
theorem openRestrictionMap_fac {U V : Opens X.toMonoid} (h : U ≤ V) :
    openRestrictionMap X h ≫ openInclusion X V = openInclusion X U :=
  liftOpen_fac _ _ _
theorem openRestrictionMap_base {U V : Opens X.toMonoid} (h : U ≤ V) (x : U) :
    (openRestrictionMap X h).hom.hom.base x = (⟨x.val, h x.property⟩ : V) := by
  apply Subtype.ext
  exact congrArg (fun m : openRestrict X U ⟶ X => m.hom.hom.base x) (openRestrictionMap_fac X h)
end BandSpace
namespace BandSpace
variable (X : Space.{u}) {U V : Opens X.toMonoid} (h : U ≤ V)
def openRestrictionBandMap : toBand.obj (openRestrict X U) ⟶ toBand.obj (openRestrict X V) :=
  InducedCategory.homMk {
    base := (Opens.toTopCat X.toMonoid).map (homOfLE h)
    c := {
      app W := X.enrichment.presheaf.map (homOfLE (show
        U.isOpenEmbedding.functor.obj ((Opens.map ((Opens.toTopCat X.toMonoid).map (homOfLE h))).obj W.unop) ≤
          V.isOpenEmbedding.functor.obj W.unop from by
            rintro _ ⟨x, hx, rfl⟩
            exact ⟨⟨x.val, h x.property⟩, hx, rfl⟩)).op
      naturality S T k := by
        change X.enrichment.presheaf.map _ ≫ X.enrichment.presheaf.map _ =
          X.enrichment.presheaf.map _ ≫ X.enrichment.presheaf.map _
        rw [← X.enrichment.presheaf.map_comp, ← X.enrichment.presheaf.map_comp]
        rfl } }

theorem openRestrictionBandMap_fac :
    openRestrictionBandMap X h ≫ toBand.map (openInclusion X V) = toBand.map (openInclusion X U) := by
  apply InducedCategory.hom_ext
  refine PresheafedSpace.hext (openRestrictionBandMap X h ≫ toBand.map (openInclusion X V)).hom (toBand.map (openInclusion X U)).hom rfl ?_
  apply heq_of_eq
  apply NatTrans.ext
  funext W
  change X.enrichment.presheaf.map _ ≫ X.enrichment.presheaf.map _ = X.enrichment.presheaf.map _
  rw [← X.enrichment.presheaf.map_comp]
  rfl

theorem openRestrictionMap_toBand : toBand.map (openRestrictionMap X h) = openRestrictionBandMap X h := by
  apply (cancel_mono (toBand.map (openInclusion X V))).mp
  rw [← toBand.map_comp, openRestrictionMap_fac, openRestrictionBandMap_fac]
end BandSpace
namespace BandSpace
variable {X : Space.{u}} {T : BandCat.{u}} {ι : Type u}
    (U : ι → Opens X.toMonoid) (V : Opens X.toMonoid)
    (h : ∀ i, U i ≤ V) (cover : V ≤ iSup U)
    (f : ∀ i, T ⟶ X.enrichment.obj (U i))
    (hf : ∀ i j, f i ≫ X.enrichment.presheaf.map (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)).op =
      f j ≫ X.enrichment.presheaf.map (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)).op)
def glueSectionHom : T ⟶ X.enrichment.obj V :=
  (existsUnique_sectionHom U V h cover f hf).choose

theorem glueSectionHom_restrict (i : ι) :
    glueSectionHom U V h cover f hf ≫ X.enrichment.presheaf.map (homOfLE (h i)).op = f i :=
  (existsUnique_sectionHom U V h cover f hf).choose_spec.1 i

include cover in
theorem sectionHom_ext (a b : T ⟶ X.enrichment.obj V)
    (hab : ∀ i, a ≫ X.enrichment.presheaf.map (homOfLE (h i)).op =
      b ≫ X.enrichment.presheaf.map (homOfLE (h i)).op) : a = b := by
  let f i := b ≫ X.enrichment.presheaf.map (homOfLE (h i)).op
  have hf : ∀ i j, f i ≫ X.enrichment.presheaf.map (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)).op =
      f j ≫ X.enrichment.presheaf.map (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)).op := by
    intro i j
    dsimp [f]
    rw [Category.assoc, Category.assoc, ← X.enrichment.presheaf.map_comp,
      ← X.enrichment.presheaf.map_comp]
    rfl
  obtain ⟨s, hs, hu⟩ := existsUnique_sectionHom U V h cover f hf
  exact (hu a hab).trans (hu b (fun _ => rfl)).symm
end BandSpace
namespace BandSpace
variable {X Y : Space.{u}} {ι : Type u} (U : ι → Opens X.toMonoid)
    (cover : iSup U = ⊤) (f : ∀ i, openRestrict X (U i) ⟶ Y)
    (hf : ∀ i j, openRestrictionMap X (show U i ⊓ U j ≤ U i from inf_le_left) ≫ f i =
      openRestrictionMap X (show U i ⊓ U j ≤ U j from inf_le_right) ≫ f j)
include hf in
theorem openCover_base_compatible (i j : ι) (x : X.toMonoid) (hi : x ∈ U i) (hj : x ∈ U j) :
    (f i).hom.hom.base ⟨x, hi⟩ = (f j).hom.hom.base ⟨x, hj⟩ := by
  have e := congrArg (fun m : openRestrict X (U i ⊓ U j) ⟶ Y =>
    m.hom.hom.base ⟨x, hi, hj⟩) (hf i j)
  change (f i).hom.hom.base ((openRestrictionMap X inf_le_left).hom.hom.base _) =
    (f j).hom.hom.base ((openRestrictionMap X inf_le_right).hom.hom.base _) at e
  simpa only [openRestrictionMap_base] using e

include cover in
theorem openCover_mem_nhds (x : X.toMonoid) : ∃ i, (U i : Set X.toMonoid) ∈ nhds x := by
  have hx : x ∈ iSup U := by rw [cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨i, (U i).isOpen.mem_nhds hi⟩

def glueOpenCoverBase : TopCat.of X.toMonoid ⟶ TopCat.of Y.toMonoid :=
  TopCat.ofHom (ContinuousMap.liftCover (fun i => (U i : Set X.toMonoid))
    (fun i => (f i).hom.hom.base.hom)
    (openCover_base_compatible U f hf) (openCover_mem_nhds U cover))

theorem glueOpenCoverBase_coe (i : ι) (x : U i) :
    glueOpenCoverBase U cover f hf x = (f i).hom.hom.base x :=
  ContinuousMap.liftCover_coe (S := fun i => (U i : Set X.toMonoid)) (φ := fun i => (f i).hom.hom.base.hom) (hφ := openCover_base_compatible U f hf) (hS := openCover_mem_nhds U cover) x
end BandSpace
namespace BandSpace
variable {X Y : Space.{u}} {ι : Type u} (U : ι → Opens X.toMonoid)
    (cover : iSup U = ⊤) (f : ∀ i, openRestrict X (U i) ⟶ Y)
    (hf : ∀ i j, openRestrictionMap X (show U i ⊓ U j ≤ U i from inf_le_left) ≫ f i =
      openRestrictionMap X (show U i ⊓ U j ≤ U j from inf_le_right) ≫ f j)
def openCoverSectionDomain (V : Opens Y.toMonoid) (i : ι) : Opens X.toMonoid :=
  (U i).isOpenEmbedding.functor.obj ((Opens.map (f i).hom.hom.base).obj V)

theorem openCoverSectionDomain_le (V : Opens Y.toMonoid) (i : ι) :
    openCoverSectionDomain U f V i ≤ (Opens.map (glueOpenCoverBase U cover f hf)).obj V := by
  rintro _ ⟨x, hx, rfl⟩
  change glueOpenCoverBase U cover f hf x.val ∈ V
  rw [glueOpenCoverBase_coe]
  exact hx

theorem openCoverSectionDomain_cover (V : Opens Y.toMonoid) :
    (Opens.map (glueOpenCoverBase U cover f hf)).obj V ≤ iSup (openCoverSectionDomain U f V) := by
  intro x hx
  have hc : x ∈ iSup U := by rw [cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hc
  apply Opens.mem_iSup.mpr
  refine ⟨i, ⟨⟨x, hi⟩, ?_, rfl⟩⟩
  change (f i).hom.hom.base ⟨x, hi⟩ ∈ V
  rw [← glueOpenCoverBase_coe U cover f hf i ⟨x, hi⟩]
  exact hx
end BandSpace
namespace BandSpace
variable {X Y : Space.{u}} {ι : Type u} (U : ι → Opens X.toMonoid)
    (f : ∀ i, openRestrict X (U i) ⟶ Y)
    (hf : ∀ i j, openRestrictionMap X (show U i ⊓ U j ≤ U i from inf_le_left) ≫ f i =
      openRestrictionMap X (show U i ⊓ U j ≤ U j from inf_le_right) ≫ f j)
include hf in
theorem openCoverSection_compatible (V : Opens Y.toMonoid) (i j : ι) :
    (f i).toMap.app V ≫ X.enrichment.presheaf.map (homOfLE (show
      openCoverSectionDomain U f V i ⊓ openCoverSectionDomain U f V j ≤
        openCoverSectionDomain U f V i from inf_le_left)).op =
    (f j).toMap.app V ≫ X.enrichment.presheaf.map (homOfLE (show
      openCoverSectionDomain U f V i ⊓ openCoverSectionDomain U f V j ≤
        openCoverSectionDomain U f V j from inf_le_right)).op := by
  have he := congrArg (fun m => (toBand.map m).hom) (hf i j)
  simp only [Functor.map_comp, openRestrictionMap_toBand] at he
  have e := PresheafedSpace.congr_app he (op V)
  let W := (U i ⊓ U j).isOpenEmbedding.functor.obj
    ((Opens.map ((openRestrictionBandMap X (show U i ⊓ U j ≤ U i from inf_le_left)).hom.base ≫
      (toBand.map (f i)).hom.base)).obj V)
  have hW : openCoverSectionDomain U f V i ⊓ openCoverSectionDomain U f V j ≤ W := by
    rintro x ⟨⟨xi, hi, exi⟩, ⟨xj, hj, exj⟩⟩
    refine ⟨⟨x, ?_⟩, ?_, rfl⟩
    · exact ⟨exi ▸ xi.property, exj ▸ xj.property⟩
    · change (f i).hom.hom.base ⟨x, _⟩ ∈ V
      subst x
      exact hi
  have e' := congrArg (fun m => m ≫ X.enrichment.presheaf.map (homOfLE hW).op) e
  change ((f i).toMap.app V ≫ X.enrichment.presheaf.map _) ≫ X.enrichment.presheaf.map _ =
    (((f j).toMap.app V ≫ X.enrichment.presheaf.map _) ≫ X.enrichment.presheaf.map _) ≫
      X.enrichment.presheaf.map _ at e'
  simp only [Category.assoc, ← X.enrichment.presheaf.map_comp] at e'
  convert e' using 1 <;> congr 2
end BandSpace
namespace BandSpace
variable {X Y : Space.{u}} {ι : Type u} (U : ι → Opens X.toMonoid)
    (cover : iSup U = ⊤) (f : ∀ i, openRestrict X (U i) ⟶ Y)
    (hf : ∀ i j, openRestrictionMap X (show U i ⊓ U j ≤ U i from inf_le_left) ≫ f i =
      openRestrictionMap X (show U i ⊓ U j ≤ U j from inf_le_right) ≫ f j)
def glueOpenCoverApp (V : Opens Y.toMonoid) : Y.enrichment.obj V ⟶
    X.enrichment.obj ((Opens.map (glueOpenCoverBase U cover f hf)).obj V) :=
  glueSectionHom (openCoverSectionDomain U f V) _ (openCoverSectionDomain_le U cover f hf V)
    (openCoverSectionDomain_cover U cover f hf V) (fun i => (f i).toMap.app V)
    (openCoverSection_compatible U f hf V)

theorem glueOpenCoverApp_restrict (V : Opens Y.toMonoid) (i : ι) :
    glueOpenCoverApp U cover f hf V ≫ X.enrichment.presheaf.map
      (homOfLE (openCoverSectionDomain_le U cover f hf V i)).op = (f i).toMap.app V :=
  glueSectionHom_restrict _ _ _ _ _ _ i

theorem openCoverSectionDomain_mono {V W : Opens Y.toMonoid} (h : V ≤ W) (i : ι) :
    openCoverSectionDomain U f V i ≤ openCoverSectionDomain U f W i := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

theorem glueOpenCoverApp_naturality {V W : Opens Y.toMonoid} (h : V ≤ W) :
    Y.enrichment.presheaf.map (homOfLE h).op ≫ glueOpenCoverApp U cover f hf V =
      glueOpenCoverApp U cover f hf W ≫ X.enrichment.presheaf.map
        ((Opens.map (glueOpenCoverBase U cover f hf)).map (homOfLE h)).op := by
  apply sectionHom_ext (openCoverSectionDomain U f V) _
    (openCoverSectionDomain_le U cover f hf V) (openCoverSectionDomain_cover U cover f hf V)
  intro i
  rw [Category.assoc, glueOpenCoverApp_restrict]
  have hn := (toBand.map (f i)).hom.c.naturality (homOfLE h).op
  change Y.enrichment.presheaf.map (homOfLE h).op ≫ (f i).toMap.app V =
    (f i).toMap.app W ≫ X.enrichment.presheaf.map _ at hn
  rw [hn]
  have e := congrArg (fun m => m ≫ X.enrichment.presheaf.map
    (homOfLE (openCoverSectionDomain_mono U f h i)).op)
    (glueOpenCoverApp_restrict U cover f hf W i)
  simp only [Category.assoc, ← X.enrichment.presheaf.map_comp] at e ⊢
  convert e.symm using 1 <;> congr 2
end BandSpace
namespace BandSpace
variable {X Y : Space.{u}} {ι : Type u} (U : ι → Opens X.toMonoid)
    (cover : iSup U = ⊤) (f : ∀ i, openRestrict X (U i) ⟶ Y)
    (hf : ∀ i j, openRestrictionMap X (show U i ⊓ U j ≤ U i from inf_le_left) ≫ f i =
      openRestrictionMap X (show U i ⊓ U j ≤ U j from inf_le_right) ≫ f j)
def glueOpenCoverBandMap : toBand.obj X ⟶ toBand.obj Y :=
  InducedCategory.homMk {
    base := glueOpenCoverBase U cover f hf
    c := {
      app V := glueOpenCoverApp U cover f hf V.unop
      naturality _ _ k := glueOpenCoverApp_naturality U cover f hf k.unop.le } }

theorem glueOpenCoverBandMap_fac (i : ι) :
    toBand.map (openInclusion X (U i)) ≫ glueOpenCoverBandMap U cover f hf = toBand.map (f i) := by
  apply InducedCategory.hom_ext
  apply PresheafedSpace.ext _ _ (by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact glueOpenCoverBase_coe U cover f hf i x)
  apply NatTrans.ext
  funext V
  change (glueOpenCoverApp U cover f hf V.unop ≫ X.enrichment.presheaf.map _) ≫
    X.enrichment.presheaf.map _ = (f i).toMap.app V.unop
  rw [Category.assoc, ← X.enrichment.presheaf.map_comp]
  convert glueOpenCoverApp_restrict U cover f hf V.unop i using 1 <;> congr 2
end BandSpace
namespace BandSpace
variable {X Y : Space.{u}} {ι : Type u} (U : ι → Opens X.toMonoid)
    (cover : iSup U = ⊤) (f : ∀ i, openRestrict X (U i) ⟶ Y)
    (hf : ∀ i j, openRestrictionMap X (show U i ⊓ U j ≤ U i from inf_le_left) ≫ f i =
      openRestrictionMap X (show U i ⊓ U j ≤ U j from inf_le_right) ≫ f j)
def glueOpenCover : X ⟶ Y := by
  let m : Map X.enrichment Y.enrichment := Map.ofBand (glueOpenCoverBandMap U cover f hf)
  refine { m with isLocal := ?_ }
  apply PointedMonoidScheme.isLocal_of_cover m.hom
    (fun i => (openRestrict X (U i)).toMonoid) (fun i => (openInclusion X (U i)).hom)
  · intro x
    have hx : x ∈ iSup U := by rw [cover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨i, ⟨x, hi⟩, rfl⟩
  · intro i
    have he := congrArg (fun k => (Map.ofBand (E := (openRestrict X (U i)).enrichment)
      (D := Y.enrichment) k).hom) (glueOpenCoverBandMap_fac U cover f hf i)
    change (openInclusion X (U i)).hom ≫ m.hom = (f i).hom at he
    rw [he]
    exact (f i).isLocal

theorem glueOpenCover_fac (i : ι) : openInclusion X (U i) ≫ glueOpenCover U cover f hf = f i := by
  apply toBand.map_injective
  exact glueOpenCoverBandMap_fac U cover f hf i
end BandSpace

namespace BandSpace
variable {X Y : Space.{u}} (f : X ⟶ Y) [hf : IsOpenImmersion f]
def openImage : Opens Y.toMonoid := ⟨Set.range f.hom.hom.base, hf.base_open.isOpen_range⟩
def openImageIso : X ≅ openRestrict Y (openImage f) where
  hom := liftOpen (openInclusion Y (openImage f)) f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨f.hom.hom.base x, ⟨x, rfl⟩⟩, rfl⟩)
  inv := liftOpen f (openInclusion Y (openImage f)) (by
    rintro _ ⟨x, rfl⟩
    exact x.property)
  hom_inv_id := by
    apply (cancel_mono f).mp
    simp only [Category.assoc, liftOpen_fac, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (openInclusion Y (openImage f))).mp
    simp only [Category.assoc, liftOpen_fac, Category.id_comp]
theorem openImageIso_hom_inclusion : (openImageIso f).hom ≫ openInclusion Y (openImage f) = f :=
  liftOpen_fac _ _ _
end BandSpace
namespace BandSpace
variable {X Y : Space.{u}} (f : X ⟶ Y) [hf : IsOpenImmersion f]
theorem openImageIso_inv_map : (openImageIso f).inv ≫ f = openInclusion Y (openImage f) :=
  liftOpen_fac _ _ _
end BandSpace

namespace BandSpace
variable (X : Space.{u}) {U V : Opens X.toMonoid} (h : U ≤ V)
theorem openRestrictionMap_app_top (a : (openRestrict X V).enrichment.obj ⊤) :
    (openRestrictionMap X h).toMap.app ⊤ a = X.enrichment.presheaf.map
      (homOfLE (show U.isOpenEmbedding.functor.obj ⊤ ≤ V.isOpenEmbedding.functor.obj ⊤ from by
        rintro _ ⟨x, _, rfl⟩
        exact ⟨⟨x.val, h x.property⟩, trivial, rfl⟩)).op a := by
  change (toBand.map (openRestrictionMap X h)).hom.c.app (op ⊤) a = _
  rw [openRestrictionMap_toBand]
  rfl
end BandSpace

namespace BandSpace
variable {X Y : Space.{u}} {ι : Type u} (U : ι → Opens X.toMonoid)
    (cover : iSup U = ⊤)
include cover in
theorem openCover_hom_ext (F G : X ⟶ Y)
    (h : ∀ i, openInclusion X (U i) ≫ F = openInclusion X (U i) ≫ G) : F = G := by
  apply Hom.ext
  suffices H : ∀ (f g : X.toMonoid ⟶ Y.toMonoid),
      (∀ i, (openInclusion X (U i)).hom ≫ f = (openInclusion X (U i)).hom ≫ g) → f = g by
    exact H F.hom G.hom (fun i => congrArg (fun m : openRestrict X (U i) ⟶ Y => m.hom) (h i))
  intro f g h
  have hb : f.hom.base = g.hom.base := by
    apply ConcreteCategory.hom_ext
    intro x
    have hx : x ∈ iSup U := by rw [cover]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact congrArg (fun m : (openRestrict X (U i)).toMonoid ⟶ Y.toMonoid => m.hom.base ⟨x, hi⟩) (h i)
  obtain ⟨f, fc⟩ := f
  obtain ⟨g, gc⟩ := g
  obtain rfl : f = g := hb
  apply SheafedSpace.hom_stalk_ext
    (InducedCategory.homMk ⟨f, fc⟩ : X.toMonoid ⟶ Y.toMonoid)
    (InducedCategory.homMk ⟨f, gc⟩ : X.toMonoid ⟶ Y.toMonoid) rfl
  intro x
  erw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  have hx : x ∈ iSup U := by rw [cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let q := (openInclusion X (U i)).hom
  let : SheafedSpace.IsOpenImmersion (openInclusion X (U i)).toMap.toBand :=
    show IsOpenImmersion (openInclusion X (U i)) from inferInstance
  let : SheafedSpace.IsOpenImmersion q := underlying_open (openInclusion X (U i)).toMap
  change (PresheafedSpace.Hom.mk f fc).stalkMap (q.hom.base ⟨x, hi⟩) =
    (PresheafedSpace.Hom.mk f gc).stalkMap (q.hom.base ⟨x, hi⟩)
  rw [← cancel_mono (q.hom.stalkMap ⟨x, hi⟩), ← PresheafedSpace.stalkMap.comp,
    ← PresheafedSpace.stalkMap.comp]
  congr 1
  exact congrArg InducedCategory.Hom.hom (h i)
end BandSpace
namespace BandSpace
variable {X Y : Space.{u}} {ι : Type u} (U : ι → Opens X.toMonoid)
    (cover : iSup U = ⊤)
def openCoverHomEquiv : (X ⟶ Y) ≃
    {f : ∀ i, openRestrict X (U i) ⟶ Y // ∀ i j,
      openRestrictionMap X (show U i ⊓ U j ≤ U i from inf_le_left) ≫ f i =
      openRestrictionMap X (show U i ⊓ U j ≤ U j from inf_le_right) ≫ f j} where
  toFun F := ⟨fun i => openInclusion X (U i) ≫ F, by
    intro i j
    rw [← Category.assoc, ← Category.assoc, openRestrictionMap_fac, openRestrictionMap_fac]⟩
  invFun f := glueOpenCover U cover f.val f.property
  left_inv F := openCover_hom_ext U cover _ F (fun i => glueOpenCover_fac _ _ _ _ i)
  right_inv f := Subtype.ext (by funext i; exact glueOpenCover_fac _ _ _ _ i)

theorem glueOpenCover_unique (f : ∀ i, openRestrict X (U i) ⟶ Y)
    (hf : ∀ i j, openRestrictionMap X (show U i ⊓ U j ≤ U i from inf_le_left) ≫ f i =
      openRestrictionMap X (show U i ⊓ U j ≤ U j from inf_le_right) ≫ f j)
    (F : X ⟶ Y) (hF : ∀ i, openInclusion X (U i) ≫ F = f i) :
    glueOpenCover U cover f hf = F := by
  apply openCover_hom_ext U cover
  intro i
  rw [glueOpenCover_fac, hF i]
end BandSpace

namespace BandSpace
variable (X : Space.{u}) (U : Opens X.toMonoid)
def openSectionsIso : X.enrichment.obj U ≅ (openRestrict X U).enrichment.obj ⊤ where
  hom := X.enrichment.presheaf.map (homOfLE (show U.isOpenEmbedding.functor.obj ⊤ ≤ U from by
    rintro _ ⟨x, _, rfl⟩; exact x.property)).op
  inv := X.enrichment.presheaf.map (homOfLE (show U ≤ U.isOpenEmbedding.functor.obj ⊤ from by
    intro x hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩)).op
  hom_inv_id := by
    rw [← X.enrichment.presheaf.map_comp]
    exact X.enrichment.presheaf.map_id _
  inv_hom_id := by
    rw [← X.enrichment.presheaf.map_comp]
    exact X.enrichment.presheaf.map_id _
end BandSpace

namespace BandSpace
variable (X : Space.{u}) {U V : Opens X.toMonoid}
theorem openSectionsIso_inv_naturality (h : U ≤ V) (a : (openRestrict X V).enrichment.obj ⊤) :
    X.enrichment.presheaf.map (homOfLE h).op ((openSectionsIso X V).inv a) =
      (openSectionsIso X U).inv ((openRestrictionMap X h).toMap.app ⊤ a) := by
  rw [openRestrictionMap_app_top]
  change (X.enrichment.presheaf.map _ ≫ X.enrichment.presheaf.map _) a =
    (X.enrichment.presheaf.map _ ≫ X.enrichment.presheaf.map _) a
  rw [← X.enrichment.presheaf.map_comp, ← X.enrichment.presheaf.map_comp]
  rfl
end BandSpace

namespace BandSpace
variable (X : Space.{u})
theorem openSections_top (a : X.enrichment.obj ⊤) :
    (openSectionsIso X ⊤).hom a = (openInclusion X ⊤).toMap.app ⊤ a := by
  rfl
end BandSpace
