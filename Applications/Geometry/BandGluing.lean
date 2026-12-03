import Applications.Geometry.BandOpenImmersion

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
