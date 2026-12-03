import Applications.Geometry.PointedMonoidCoproduct
import Applications.Geometry.PointedMonoidGeometricGluing
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Limits

/-! # Products of intrinsic pointed monoid schemes

Open-cover descent supplies the arbitrary-source universal properties required
for products; the affine algebra construction alone does not assert them.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open PointedMonoidAlgebra PointedMonoidSpectrum PointedMonoidSheaf AlgebraicGeometry
open scoped TensorProduct
universe u
namespace PointedMonoidScheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OpenCoverDescent
variable {ι : Type u} (X : ι → Space.{u}) (Y : Space.{u}) (f : ∀ i, X i ⟶ Y)
  [∀ i, SheafedSpace.IsOpenImmersion (f i)]

/-- Cyclic permutation of the actual threefold intersection of open charts. -/
def triple (i j k : ι) :
    pullback (pullback.fst (f i) (f j)) (pullback.fst (f i) (f k)) ⟶
      pullback (pullback.fst (f j) (f k)) (pullback.fst (f j) (f i)) := by
  refine (pullbackRightPullbackFstIso _ _ _).hom ≫ ?_
  refine ?_ ≫ (pullbackSymmetry _ _).hom
  refine ?_ ≫ (pullbackRightPullbackFstIso _ _ _).inv
  refine pullback.map _ _ _ _ (pullbackSymmetry _ _).hom (𝟙 _) (𝟙 _) ?_ ?_
  · simp [pullback.condition]
  · simp

@[simp, reassoc] theorem triple_fst_fst (i j k : ι) :
    triple X Y f i j k ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd _ _ := by unfold triple; simp
@[simp, reassoc] theorem triple_fst_snd (i j k : ι) :
    triple X Y f i j k ≫ pullback.fst _ _ ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ pullback.snd _ _ := by unfold triple; simp
@[simp, reassoc] theorem triple_snd_fst (i j k : ι) :
    triple X Y f i j k ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ pullback.snd _ _ := by unfold triple; simp
@[simp, reassoc] theorem triple_snd_snd (i j k : ι) :
    triple X Y f i j k ≫ pullback.snd _ _ ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ pullback.fst _ _ := by unfold triple; simp

/-- Native sheafed-space gluing data formed from an actual open chart family. -/
def data : SheafedSpace.GlueData PointedCommMonCat.{u} where
  J := ι
  U := X
  V ij := pullback (f ij.1) (f ij.2)
  f _ _ := pullback.fst _ _
  f_id _ := inferInstance
  t _ _ := (pullbackSymmetry _ _).hom
  t_id _ := by simp
  t' := triple X Y f
  t_fac i j k := by apply pullback.hom_ext <;> simp
  cocycle i j k := by
    apply pullback.hom_ext <;> apply pullback.hom_ext <;>
      simp [Category.assoc, pullback.condition]
  f_open := by infer_instance

/-- The canonical map from the native gluing to the covered space. -/
def fromGlued : (data X Y f).toGlueData.glued ⟶ Y :=
  Multicoequalizer.desc (data X Y f).toGlueData.diagram Y f (fun ij => by
    change pullback.fst _ _ ≫ _ = ((pullbackSymmetry _ _).hom ≫ pullback.fst _ _) ≫ _
    simpa [MultispanShape.prod] using (pullback.condition (f := f ij.1) (g := f ij.2)))

@[simp, reassoc] theorem ι_fromGlued (i : ι) :
    (data X Y f).toGlueData.ι i ≫ fromGlued X Y f = f i :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- Distinct chart representatives with the same image are identified through
the actual pullback overlap. -/
theorem fromGlued_injective : Function.Injective (fromGlued X Y f).hom.base := by
  intro x y h
  obtain ⟨i, x, rfl⟩ := (data X Y f).ι_jointly_surjective x
  obtain ⟨j, y, rfl⟩ := (data X Y f).ι_jointly_surjective y
  have hi := congrArg (fun g => g.hom.base x) (ι_fromGlued X Y f i)
  have hj := congrArg (fun g => g.hom.base y) (ι_fromGlued X Y f j)
  have hxy : (f i).hom.base x = (f j).hom.base y := hi.symm.trans (h.trans hj)
  let F := SheafedSpace.forget PointedCommMonCat.{u} ⋙ CategoryTheory.forget TopCat
  have hp := (IsPullback.of_hasPullback (f i) (f j)).map F
  obtain ⟨z, hz, hz'⟩ := Types.exists_of_isPullback hp x y hxy
  have hc := congrArg (fun g => g.hom.base z) ((data X Y f).toGlueData.glue_condition i j)
  change (pullback.fst (f i) (f j)).hom.base z = x at hz
  change (pullback.snd (f i) (f j)).hom.base z = y at hz'
  have ht : (data X Y f).t i j ≫ (data X Y f).f j i = pullback.snd (f i) (f j) := by
    simp [data]
  rw [← Category.assoc, ht] at hc
  change ((data X Y f).toGlueData.ι j).hom.base ((pullback.snd (f i) (f j)).hom.base z) =
    ((data X Y f).toGlueData.ι i).hom.base ((pullback.fst (f i) (f j)).hom.base z) at hc
  simpa only [hz, hz'] using hc.symm

/-- The canonical map is open because its restrictions to all gluing charts are open. -/
theorem fromGlued_isOpenMap : IsOpenMap (fromGlued X Y f).hom.base := by
  intro U hU
  have he : (fromGlued X Y f).hom.base '' U =
      ⋃ i, (f i).hom.base '' ((data X Y f).toGlueData.ι i).hom.base ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, z, rfl⟩ := (data X Y f).ι_jointly_surjective x
      exact Set.mem_iUnion.mpr ⟨i, z, hx,
        (congrArg (fun g => g.hom.base z) (ι_fromGlued X Y f i)).symm⟩
    · intro hy
      obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
      exact ⟨((data X Y f).toGlueData.ι i).hom.base z, hz,
        congrArg (fun g => g.hom.base z) (ι_fromGlued X Y f i)⟩
  rw [he]
  apply isOpen_iUnion
  intro i
  exact (PresheafedSpace.IsOpenImmersion.base_open (f := (f i).hom)).isOpenMap _ (hU.preimage (by fun_prop))

instance fromGlued_stalk_isIso (x : (data X Y f).toGlueData.glued) :
    IsIso ((fromGlued X Y f).hom.stalkMap x) := by
  obtain ⟨i, z, rfl⟩ := (data X Y f).ι_jointly_surjective x
  have h := PresheafedSpace.stalkMap.congr_hom _ _
    (congrArg (fun g => g.hom) (ι_fromGlued X Y f i)) z
  change (((data X Y f).toGlueData.ι i).hom ≫ (fromGlued X Y f).hom).stalkMap z = _ at h
  rw [PresheafedSpace.stalkMap.comp, ← IsIso.eq_comp_inv] at h
  rw [h]
  infer_instance

instance fromGlued_isOpenImmersion : SheafedSpace.IsOpenImmersion (fromGlued X Y f) :=
  SheafedSpace.IsOpenImmersion.of_stalk_iso _
    (.of_continuous_injective_isOpenMap (by fun_prop)
      (fromGlued_injective X Y f) (fromGlued_isOpenMap X Y f))

/-- Joint coverage upgrades the canonical open immersion to an isomorphism. -/
def comparison (h : ∀ y : Y, ∃ i x, (f i).hom.base x = y) :
    (data X Y f).toGlueData.glued ≅ Y := by
  have : Epi (fromGlued X Y f).hom.base := (TopCat.epi_iff_surjective _).mpr (by
    intro y
    obtain ⟨i, x, rfl⟩ := h y
    exact ⟨((data X Y f).toGlueData.ι i).hom.base x,
      congrArg (fun g => g.hom.base x) (ι_fromGlued X Y f i)⟩)
  have := SheafedSpace.IsOpenImmersion.to_iso (fromGlued X Y f)
  exact asIso (fromGlued X Y f)

/-- Compatible pointed sheafed-space maps descend along every genuine open cover. -/
def desc (h : ∀ y : Y, ∃ i x, (f i).hom.base x = y) {Z : Space.{u}}
    (g : ∀ i, X i ⟶ Z)
    (hg : ∀ i j, pullback.fst (f i) (f j) ≫ g i = pullback.snd (f i) (f j) ≫ g j) : Y ⟶ Z :=
  (comparison X Y f h).inv ≫ Multicoequalizer.desc (data X Y f).toGlueData.diagram Z g
    (fun ij => by
      change pullback.fst (f ij.1) (f ij.2) ≫ g ij.1 =
        ((pullbackSymmetry (f ij.1) (f ij.2)).hom ≫ pullback.fst _ _) ≫ g ij.2
      simpa using hg ij.1 ij.2)

@[simp] theorem chart_desc (h : ∀ y : Y, ∃ i x, (f i).hom.base x = y) {Z : Space.{u}}
    (g : ∀ i, X i ⟶ Z)
    (hg : ∀ i j, pullback.fst (f i) (f j) ≫ g i = pullback.snd (f i) (f j) ≫ g j) (i : ι) :
    f i ≫ desc X Y f h g hg = g i := by
  rw [← ι_fromGlued X Y f i]
  change ((data X Y f).toGlueData.ι i ≫ (comparison X Y f h).hom) ≫
    (comparison X Y f h).inv ≫ _ = _
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact Multicoequalizer.π_desc _ _ _ _ _

/-- Maps are determined by their restrictions to any intrinsic open cover. -/
theorem hom_ext (h : ∀ y : Y, ∃ i x, (f i).hom.base x = y) {Z : Space.{u}}
    (g k : Y ⟶ Z) (hg : ∀ i, f i ≫ g = f i ≫ k) : g = k := by
  apply (cancel_epi (comparison X Y f h).hom).mp
  apply Multicoequalizer.hom_ext (data X Y f).toGlueData.diagram
  intro i
  change (data X Y f).toGlueData.ι i ≫ fromGlued X Y f ≫ g =
    (data X Y f).toGlueData.ι i ≫ fromGlued X Y f ≫ k
  rw [← Category.assoc, ← Category.assoc, ι_fromGlued]
  exact hg i

end OpenCoverDescent

namespace Scheme
variable {ι : Type u} (X : ι → Scheme.{u}) (Y : Scheme.{u}) (f : ∀ i, X i ⟶ Y)
  [∀ i, SheafedSpace.IsOpenImmersion (f i).toHom]
  (h : ∀ y : Y, ∃ i x, (f i).toHom.hom.base x = y)

/-- Local stalk maps descend through arbitrary intrinsic open covers. -/
def coverDesc {Z : Scheme.{u}} (g : ∀ i, X i ⟶ Z)
    (hg : ∀ i j, pullback.fst (f i).toHom (f j).toHom ≫ (g i).toHom =
      pullback.snd (f i).toHom (f j).toHom ≫ (g j).toHom) : Y ⟶ Z where
  toHom := OpenCoverDescent.desc (fun i => (X i).toSheafedSpace) Y.toSheafedSpace
    (fun i => (f i).toHom) h (fun i => (g i).toHom) hg
  isLocal := by
    apply isLocal_of_cover _ (fun i => (X i).toSheafedSpace) (fun i => (f i).toHom) h
    intro i
    rw [OpenCoverDescent.chart_desc (fun i => (X i).toSheafedSpace) Y.toSheafedSpace
      (fun i => (f i).toHom) h (fun i => (g i).toHom) hg i]
    exact (g i).isLocal

@[simp] theorem coverDesc_chart {Z : Scheme.{u}} (g : ∀ i, X i ⟶ Z)
    (hg : ∀ i j, pullback.fst (f i).toHom (f j).toHom ≫ (g i).toHom =
      pullback.snd (f i).toHom (f j).toHom ≫ (g j).toHom) (i : ι) :
    f i ≫ coverDesc X Y f h g hg = g i :=
  Hom.ext (OpenCoverDescent.chart_desc _ _ _ h (fun i => (g i).toHom) hg i)

include h in
/-- Equality of intrinsic maps can be tested on any open cover. -/
theorem cover_hom_ext {Z : Scheme.{u}} (g k : Y ⟶ Z)
    (hg : ∀ i, f i ≫ g = f i ≫ k) : g = k :=
  Hom.ext (OpenCoverDescent.hom_ext _ _ _ h g.toHom k.toHom
    (fun i => congrArg Hom.toHom (hg i)))

end Scheme

namespace Scheme
open PointedMonoidAtlasExtension

/-- Actual affine coordinate maps for the small intrinsic affine-open index. -/
def affineChart {X : Scheme.{u}} (i : Chart X) : affine i.monoid ⟶ X :=
  i.iso.hom ≫ X.ofRestrict i.val

instance {X : Scheme.{u}} (i : Chart X) : SheafedSpace.IsOpenImmersion (affineChart i).toHom := by
  change SheafedSpace.IsOpenImmersion (i.iso.hom.toHom ≫ (X.ofRestrict i.val).toHom)
  infer_instance

/-- The internally chosen affine coordinates cover every intrinsic scheme. -/
theorem affineChart_cover (X : Scheme.{u}) (x : X) :
    ∃ i : Chart X, ∃ p, (affineChart i).toHom.hom.base p = x := by
  obtain ⟨i, hi, _⟩ := exists_chart_subset X ⊤ x trivial
  obtain ⟨q, hq⟩ := (Chart.embedding_range i).ge hi
  refine ⟨i, (affine i.monoid).restrictTopIso.hom.toHom.hom.base q, ?_⟩
  exact hq

/-- Product projections on the affine associated to the actual pointed coproduct. -/
def affineProductFst (A B : PointedCommMonCat.{u}) : affine (A ⨿ B) ⟶ affine A := affineMap coprod.inl

def affineProductSnd (A B : PointedCommMonCat.{u}) : affine (A ⨿ B) ⟶ affine B := affineMap coprod.inr

theorem affineMap_comp {A B C : PointedCommMonCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    affineMap (f ≫ g) = affineMap g ≫ affineMap f :=
  spec.map_comp g.op f.op

/-- Pairing on affine sources is derived from the pointed coproduct universal property. -/
def affinePair {A B C : PointedCommMonCat.{u}} (f : affine C ⟶ affine A) (g : affine C ⟶ affine B) :
    affine C ⟶ affine (A ⨿ B) :=
  affineMap (coprod.desc ((affineHomEquiv A C).symm f) ((affineHomEquiv B C).symm g))

@[simp] theorem affinePair_fst {A B C : PointedCommMonCat.{u}}
    (f : affine C ⟶ affine A) (g : affine C ⟶ affine B) :
    affinePair f g ≫ affineProductFst A B = f := by
  unfold affinePair affineProductFst
  rw [← affineMap_comp, coprod.inl_desc]
  exact (affineHomEquiv A C).apply_symm_apply f

@[simp] theorem affinePair_snd {A B C : PointedCommMonCat.{u}}
    (f : affine C ⟶ affine A) (g : affine C ⟶ affine B) :
    affinePair f g ≫ affineProductSnd A B = g := by
  unfold affinePair affineProductSnd
  rw [← affineMap_comp, coprod.inr_desc]
  exact (affineHomEquiv B C).apply_symm_apply g

private theorem affineProduct_ext_affine {A B C : PointedCommMonCat.{u}}
    (f g : affine C ⟶ affine (A ⨿ B))
    (h₁ : f ≫ affineProductFst A B = g ≫ affineProductFst A B)
    (h₂ : f ≫ affineProductSnd A B = g ≫ affineProductSnd A B) : f = g := by
  obtain ⟨f, rfl⟩ := (affineHomEquiv (A ⨿ B) C).surjective f
  obtain ⟨g, rfl⟩ := (affineHomEquiv (A ⨿ B) C).surjective g
  apply congrArg (affineHomEquiv (A ⨿ B) C)
  apply coprod.hom_ext
  · apply (affineHomEquiv A C).injective
    change affineMap ((coprod.inl : A ⟶ A ⨿ B) ≫ f) = affineMap ((coprod.inl : A ⟶ A ⨿ B) ≫ g)
    rw [affineMap_comp, affineMap_comp]
    exact h₁
  · apply (affineHomEquiv B C).injective
    change affineMap ((coprod.inr : B ⟶ A ⨿ B) ≫ f) = affineMap ((coprod.inr : B ⟶ A ⨿ B) ≫ g)
    rw [affineMap_comp, affineMap_comp]
    exact h₂

/-- Joint uniqueness of affine product projections holds for arbitrary, possibly
nonaffine or empty, intrinsic sources. -/
theorem affineProduct_hom_ext {A B : PointedCommMonCat.{u}} {X : Scheme.{u}}
    (f g : X ⟶ affine (A ⨿ B))
    (h₁ : f ≫ affineProductFst A B = g ≫ affineProductFst A B)
    (h₂ : f ≫ affineProductSnd A B = g ≫ affineProductSnd A B) : f = g := by
  apply cover_hom_ext (fun i : Chart X => affine i.monoid) X affineChart (affineChart_cover X)
  intro i
  apply affineProduct_ext_affine
  · simpa only [Category.assoc] using congrArg (affineChart i ≫ ·) h₁
  · simpa only [Category.assoc] using congrArg (affineChart i ≫ ·) h₂

/-- Compatibility of affine pairings is proved on the actual overlaps, which
need not be affine. -/
private theorem pair_compatible {A B : PointedCommMonCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ affine A) (g : X ⟶ affine B) (i j : Chart X) :
    pullback.fst (affineChart i).toHom (affineChart j).toHom ≫
        (affinePair (affineChart i ≫ f) (affineChart i ≫ g)).toHom =
      pullback.snd (affineChart i).toHom (affineChart j).toHom ≫
        (affinePair (affineChart j ≫ f) (affineChart j ≫ g)).toHom := by
  let W : Scheme.{u} := ⟨pullback (affineChart i).toHom (affineChart j).toHom,
    LocallyAffine.of_openImmersion (pullback.fst (affineChart i).toHom (affineChart j).toHom)
      (affine i.monoid).locallyAffine⟩
  let a : W ⟶ affine i.monoid := ⟨pullback.fst _ _, isLocal_of_openImmersion _⟩
  let b : W ⟶ affine j.monoid := ⟨pullback.snd _ _, isLocal_of_openImmersion _⟩
  have hab : a ≫ affineChart i = b ≫ affineChart j := Hom.ext pullback.condition
  apply congrArg Hom.toHom (affineProduct_hom_ext
    (a ≫ affinePair (affineChart i ≫ f) (affineChart i ≫ g))
    (b ≫ affinePair (affineChart j ≫ f) (affineChart j ≫ g)) ?_ ?_)
  · simpa only [Category.assoc, affinePair_fst] using congrArg (· ≫ f) hab
  · simpa only [Category.assoc, affinePair_snd] using congrArg (· ≫ g) hab

/-- Pairing into an affine product from every intrinsic scheme, constructed by
affine-cover descent rather than supplied as a universal-property field. -/
def pairToAffine {A B : PointedCommMonCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ affine A) (g : X ⟶ affine B) : X ⟶ affine (A ⨿ B) :=
  coverDesc (fun i : Chart X => affine i.monoid) X affineChart (affineChart_cover X)
    (fun i => affinePair (affineChart i ≫ f) (affineChart i ≫ g)) (pair_compatible f g)

@[simp] theorem pairToAffine_chart {A B : PointedCommMonCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ affine A) (g : X ⟶ affine B) (i : Chart X) :
    affineChart i ≫ pairToAffine f g = affinePair (affineChart i ≫ f) (affineChart i ≫ g) :=
  coverDesc_chart _ _ _ _ _ _ i

@[simp] theorem pairToAffine_fst {A B : PointedCommMonCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ affine A) (g : X ⟶ affine B) : pairToAffine f g ≫ affineProductFst A B = f := by
  apply cover_hom_ext (fun i : Chart X => affine i.monoid) X affineChart (affineChart_cover X)
  intro i
  rw [← Category.assoc, pairToAffine_chart, affinePair_fst]

@[simp] theorem pairToAffine_snd {A B : PointedCommMonCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ affine A) (g : X ⟶ affine B) : pairToAffine f g ≫ affineProductSnd A B = g := by
  apply cover_hom_ext (fun i : Chart X => affine i.monoid) X affineChart (affineChart_cover X)
  intro i
  rw [← Category.assoc, pairToAffine_chart, affinePair_snd]

/-- The coproduct affine is a categorical product in the full intrinsic scheme
category, with all nonaffine and empty sources included. -/
def affineProductIsLimit (A B : PointedCommMonCat.{u}) :
    IsLimit (BinaryFan.mk (affineProductFst A B) (affineProductSnd A B)) :=
  BinaryFan.isLimitMk (fun s => pairToAffine s.fst s.snd)
    (fun _ => pairToAffine_fst _ _) (fun _ => pairToAffine_snd _ _)
    (fun s m hm₁ hm₂ => affineProduct_hom_ext m (pairToAffine s.fst s.snd)
      (hm₁.trans (pairToAffine_fst _ _).symm) (hm₂.trans (pairToAffine_snd _ _).symm))

/-- The affine of the two-element monoid is the intrinsic base scheme. -/
def baseScheme : Scheme.{u} := affine fOne

/-- Every map to the intrinsic base scheme is unique, including on nonaffine sources. -/
theorem baseScheme_hom_ext {X : Scheme.{u}} (f g : X ⟶ baseScheme) : f = g := by
  apply cover_hom_ext (fun i : Chart X => affine i.monoid) X affineChart (affineChart_cover X)
  intro i
  apply (affineHomEquiv fOne i.monoid).symm.injective
  exact Subsingleton.elim _ _

private theorem baseMap_compatible (X : Scheme.{u}) (i j : Chart X) :
    pullback.fst (affineChart i).toHom (affineChart j).toHom ≫
        (affineMap (fOneMap i.monoid)).toHom =
      pullback.snd (affineChart i).toHom (affineChart j).toHom ≫
        (affineMap (fOneMap j.monoid)).toHom := by
  let W : Scheme.{u} := ⟨pullback (affineChart i).toHom (affineChart j).toHom,
    LocallyAffine.of_openImmersion (pullback.fst (affineChart i).toHom (affineChart j).toHom)
      (affine i.monoid).locallyAffine⟩
  let a : W ⟶ affine i.monoid := ⟨pullback.fst _ _, isLocal_of_openImmersion _⟩
  let b : W ⟶ affine j.monoid := ⟨pullback.snd _ _, isLocal_of_openImmersion _⟩
  exact congrArg Hom.toHom (baseScheme_hom_ext
    (a ≫ affineMap (fOneMap i.monoid)) (b ≫ affineMap (fOneMap j.monoid)))

/-- The structural map is constructed by actual affine-cover descent. -/
def toBase (X : Scheme.{u}) : X ⟶ baseScheme :=
  coverDesc (fun i : Chart X => affine i.monoid) X affineChart (affineChart_cover X)
    (fun i => affineMap (fOneMap i.monoid)) (baseMap_compatible X)

/-- The intrinsic base is terminal in the full category. -/
def baseSchemeIsTerminal : IsTerminal baseScheme.{u} := by
  let h (X : Scheme.{u}) : Unique (X ⟶ baseScheme) := ⟨⟨toBase X⟩, fun _ => baseScheme_hom_ext _ _⟩
  exact IsTerminal.ofUnique _

end Scheme
end PointedMonoidScheme

namespace PointedMonoidAtlasExtension
open PointedMonoidBaseExtension
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The affine contracted-ring comparison is natural for all pointed maps. -/
theorem affineComparison_natural {A B : PointedCommMonCat.{u}} (f : A ⟶ B) :
    map (PointedMonoidScheme.Scheme.affineMap f) ≫ (affineComparison A).hom =
      (affineComparison B).hom ≫ PointedMonoidBaseExtension.affineMap f := by
  let h : (⊤ : Opens (space B)) ≤ (Opens.map (spectrumMap f)).obj ⊤ := by intro x _; trivial
  have : IsIso (map ((PointedMonoidScheme.Scheme.affine B).ofRestrict ⊤)) :=
    (extensionFunctor.mapIso (PointedMonoidScheme.Scheme.affine B).restrictTopIso).isIso_hom
  apply (cancel_epi (map ((PointedMonoidScheme.Scheme.affine B).ofRestrict ⊤))).mp
  rw [← Category.assoc, ← map_comp, ← OpenPresentation.restrictedMap_ι f ⊤ ⊤ h,
    map_comp, Category.assoc, affineComparison_open]
  change map (OpenPresentation.restrictedMap f ⊤ ⊤ h) ≫
    presentationComparison ⟨A, ⊤⟩ ≫ (openExtension A ⊤).ι = _
  rw [← Category.assoc, presentationComparison_natural,
    Category.assoc, OpenPresentation.map_restrictedMap, openMap_ι,
    ← Category.assoc]
  exact (congrArg (· ≫ PointedMonoidBaseExtension.affineMap f)
    (affineComparison_open B ⊤)).symm.trans (Category.assoc _ _ _)

/-- The global extension of the intrinsic terminal object recovers Spec Z. -/
def baseComparison : extension PointedMonoidScheme.Scheme.baseScheme.{u} ≅
    Spec (CommRingCat.of (ULift.{u} ℤ)) :=
  affineComparison fOne ≪≫ AlgebraicGeometry.Scheme.Spec.mapIso fOneIntegerIso.symm.op

/-- The affine categorical product extends to the spectrum of the ordinary
integer tensor product, with its ring comparison constructed from universal properties. -/
def affineProductComparison (A B : PointedCommMonCat.{u}) :
    extension (PointedMonoidScheme.Scheme.affine (A ⨿ B)) ≅
      Spec (CommRingCat.of (Extension A ⊗[ℤ] Extension B)) :=
  affineComparison (A ⨿ B) ≪≫ AlgebraicGeometry.Scheme.Spec.mapIso (coproductTensorIso A B).symm.op

/-- The ordinary affine projections satisfy the full scheme product universal
property, by the ring coproduct and the native Spec adjunction. -/
def ordinaryAffineProductIsLimit (A B : PointedCommMonCat.{u}) :
    IsLimit (BinaryFan.mk
      (PointedMonoidBaseExtension.affineMap (coprod.inl : A ⟶ A ⨿ B))
      (PointedMonoidBaseExtension.affineMap (coprod.inr : B ⟶ A ⨿ B))) :=
  mapIsLimitOfPreservesOfIsLimit AlgebraicGeometry.Scheme.Spec _ _
    (BinaryCofan.IsColimit.op (extendedCoproductIsColimit A B))

/-- Global ring extension preserves the intrinsic affine product cone, with
all ordinary scheme sources in its universal property. -/
def extendedAffineProductIsLimit (A B : PointedCommMonCat.{u}) :
    IsLimit (BinaryFan.mk
      (map (PointedMonoidScheme.Scheme.affineProductFst A B))
      (map (PointedMonoidScheme.Scheme.affineProductSnd A B))) := by
  unfold PointedMonoidScheme.Scheme.affineProductFst PointedMonoidScheme.Scheme.affineProductSnd
  let L := ordinaryAffineProductIsLimit A B
  refine BinaryFan.isLimitMk (fun s => L.lift
    (BinaryFan.mk (s.fst ≫ (affineComparison A).hom) (s.snd ≫ (affineComparison B).hom)) ≫
      (affineComparison (A ⨿ B)).inv) ?_ ?_ ?_
  · intro s
    apply (cancel_mono (affineComparison A).hom).mp
    rw [Category.assoc, Category.assoc, affineComparison_natural,
      Iso.inv_hom_id_assoc]
    exact L.fac _ ⟨WalkingPair.left⟩
  · intro s
    apply (cancel_mono (affineComparison B).hom).mp
    rw [Category.assoc, Category.assoc, affineComparison_natural,
      Iso.inv_hom_id_assoc]
    exact L.fac _ ⟨WalkingPair.right⟩
  · intro s m h₁ h₂
    apply (cancel_mono (affineComparison (A ⨿ B)).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply L.hom_ext
    rintro ⟨j⟩
    cases j
    · change (m ≫ (affineComparison (A ⨿ B)).hom) ≫
        PointedMonoidBaseExtension.affineMap (coprod.inl : A ⟶ A ⨿ B) = _
      rw [Category.assoc, ← affineComparison_natural, ← Category.assoc, h₁,
        L.fac _ ⟨WalkingPair.left⟩]
      rfl
    · change (m ≫ (affineComparison (A ⨿ B)).hom) ≫
        PointedMonoidBaseExtension.affineMap (coprod.inr : B ⟶ A ⨿ B) = _
      rw [Category.assoc, ← affineComparison_natural, ← Category.assoc, h₂,
        L.fac _ ⟨WalkingPair.right⟩]
      rfl

end PointedMonoidAtlasExtension

namespace PointedMonoidScheme.Scheme
open PointedMonoidAtlasExtension
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

instance mono_of_openImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f.toHom] : Mono f :=
  forget.mono_of_mono_map (inferInstance : Mono f.toHom)

/-- Factor an intrinsic map through an open immersion when its image lies there. -/
def factorOpen {X Y Z : Scheme.{u}} (i : X ⟶ Z) [SheafedSpace.IsOpenImmersion i.toHom]
    (f : Y ⟶ Z) (h : Set.range f.toHom.hom.base ⊆ Set.range i.toHom.hom.base) : Y ⟶ X :=
  ⟨PointedMonoidScheme.liftOpen i.toHom f.toHom h,
    isLocal_liftOpen i.toHom f.toHom h f.isLocal⟩

@[simp] theorem factorOpen_fac {X Y Z : Scheme.{u}} (i : X ⟶ Z)
    [SheafedSpace.IsOpenImmersion i.toHom] (f : Y ⟶ Z)
    (h : Set.range f.toHom.hom.base ⊆ Set.range i.toHom.hom.base) :
    factorOpen i f h ≫ i = f := Hom.ext (liftOpen_fac _ _ _)

theorem affineChart_range {X : Scheme.{u}} (i : Chart X) :
    Set.range (affineChart i).toHom.hom.base = i.val := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact (i.iso.hom.toHom.hom.base p).property
  · intro hx
    refine ⟨i.iso.inv.toHom.hom.base ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val
      (congrArg (fun f => f.toHom.hom.base ⟨x, hx⟩) i.iso.inv_hom_id)

namespace ProductAtlas
variable (X Y : Scheme.{u})
abbrev Index := Chart X × Chart Y

def obj (i : Index X Y) : Scheme.{u} := affine (i.1.monoid ⨿ i.2.monoid)
def left (i : Index X Y) : obj X Y i ⟶ X := affineProductFst _ _ ≫ affineChart i.1
def right (i : Index X Y) : obj X Y i ⟶ Y := affineProductSnd _ _ ≫ affineChart i.2

/-- An overlap is the simultaneous inverse image of the two target chart opens. -/
def overlapOpen (i j : Index X Y) : Opens (obj X Y i) :=
  (Opens.map (left X Y i).toHom.hom.base).obj j.1.val ⊓
    (Opens.map (right X Y i).toHom.hom.base).obj j.2.val

def overlap (i j : Index X Y) : Scheme.{u} := (obj X Y i).restrict (overlapOpen X Y i j)
def inclusion (i j : Index X Y) : overlap X Y i j ⟶ obj X Y i :=
  (obj X Y i).ofRestrict (overlapOpen X Y i j)

instance (i j : Index X Y) : SheafedSpace.IsOpenImmersion (inclusion X Y i j).toHom := by
  unfold inclusion
  infer_instance

/-- Both projections jointly determine a map into a product chart. -/
theorem hom_ext {W : Scheme.{u}} (i : Index X Y) (f g : W ⟶ obj X Y i)
    (hl : f ≫ left X Y i = g ≫ left X Y i)
    (hr : f ≫ right X Y i = g ≫ right X Y i) : f = g := by
  apply affineProduct_hom_ext
  · apply (cancel_mono (affineChart i.1)).mp
    exact hl
  · apply (cancel_mono (affineChart i.2)).mp
    exact hr

/-- Lift the first coordinate of an overlap into its target affine chart. -/
def leftLift (i j : Index X Y) : overlap X Y i j ⟶ affine j.1.monoid :=
  factorOpen (affineChart j.1) (inclusion X Y i j ≫ left X Y i) (by
    rintro _ ⟨p, rfl⟩
    rw [affineChart_range]
    exact p.property.1)

def rightLift (i j : Index X Y) : overlap X Y i j ⟶ affine j.2.monoid :=
  factorOpen (affineChart j.2) (inclusion X Y i j ≫ right X Y i) (by
    rintro _ ⟨p, rfl⟩
    rw [affineChart_range]
    exact p.property.2)

/-- The overlap map into the target product chart is forced by its two coordinates. -/
def toChart (i j : Index X Y) : overlap X Y i j ⟶ obj X Y j :=
  pairToAffine (leftLift X Y i j) (rightLift X Y i j)

@[simp] theorem toChart_left (i j : Index X Y) :
    toChart X Y i j ≫ left X Y j = inclusion X Y i j ≫ left X Y i := by
  unfold toChart left
  rw [← Category.assoc, pairToAffine_fst]
  exact factorOpen_fac _ _ _

@[simp] theorem toChart_right (i j : Index X Y) :
    toChart X Y i j ≫ right X Y j = inclusion X Y i j ≫ right X Y i := by
  unfold toChart right
  rw [← Category.assoc, pairToAffine_snd]
  exact factorOpen_fac _ _ _

theorem left_mem (i : Index X Y) (p : obj X Y i) :
    (left X Y i).toHom.hom.base p ∈ i.1.val :=
  (affineChart_range i.1).le ⟨(affineProductFst _ _).toHom.hom.base p, rfl⟩

theorem right_mem (i : Index X Y) (p : obj X Y i) :
    (right X Y i).toHom.hom.base p ∈ i.2.val :=
  (affineChart_range i.2).le ⟨(affineProductSnd _ _).toHom.hom.base p, rfl⟩

@[simp] theorem overlapOpen_self (i : Index X Y) : overlapOpen X Y i i = ⊤ := by
  ext p
  exact iff_true_intro ⟨left_mem X Y i p, right_mem X Y i p⟩

instance inclusion_self_isIso (i : Index X Y) : IsIso (inclusion X Y i i) := by
  dsimp only [inclusion, overlap]
  rw [overlapOpen_self]
  exact (obj X Y i).restrictTopIso.isIso_hom

/-- The actual transition between the two overlap opens. -/
def transition (i j : Index X Y) : overlap X Y i j ⟶ overlap X Y j i :=
  factorOpen (inclusion X Y j i) (toChart X Y i j) (by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨(toChart X Y i j).toHom.hom.base p, ?_⟩, rfl⟩
    constructor
    · have h := congrArg (fun f => f.toHom.hom.base p) (toChart_left X Y i j)
      change (left X Y j).toHom.hom.base ((toChart X Y i j).toHom.hom.base p) ∈ i.1.val
      exact h.symm ▸ left_mem X Y i p.val
    · have h := congrArg (fun f => f.toHom.hom.base p) (toChart_right X Y i j)
      change (right X Y j).toHom.hom.base ((toChart X Y i j).toHom.hom.base p) ∈ i.2.val
      exact h.symm ▸ right_mem X Y i p.val)

@[simp] theorem transition_inclusion (i j : Index X Y) :
    transition X Y i j ≫ inclusion X Y j i = toChart X Y i j := factorOpen_fac _ _ _

@[simp, reassoc] theorem transition_left (i j : Index X Y) :
    transition X Y i j ≫ inclusion X Y j i ≫ left X Y j = inclusion X Y i j ≫ left X Y i := by
  rw [← Category.assoc, transition_inclusion, toChart_left]

@[simp, reassoc] theorem transition_right (i j : Index X Y) :
    transition X Y i j ≫ inclusion X Y j i ≫ right X Y j = inclusion X Y i j ≫ right X Y i := by
  rw [← Category.assoc, transition_inclusion, toChart_right]

/-- The overlap transition has the actual inverse transition. -/
@[simp] theorem transition_inv (i j : Index X Y) :
    transition X Y i j ≫ transition X Y j i = 𝟙 _ := by
  apply (cancel_mono (inclusion X Y i j)).mp
  apply hom_ext X Y i <;> simp only [Category.assoc, transition_left, transition_right, Category.id_comp]

instance transition_isIso (i j : Index X Y) : IsIso (transition X Y i j) :=
  ⟨⟨transition X Y j i, transition_inv X Y i j, transition_inv X Y j i⟩⟩

@[simp] theorem transition_self (i : Index X Y) : transition X Y i i = 𝟙 _ := by
  apply (cancel_mono (inclusion X Y i i)).mp
  apply hom_ext X Y i <;> simp only [Category.assoc, transition_left, transition_right, Category.id_comp]

/-- The native pullback realizes each threefold chart intersection. -/
def tripleObj (i j k : Index X Y) : Scheme.{u} :=
  ⟨pullback (inclusion X Y i j).toHom (inclusion X Y i k).toHom,
    LocallyAffine.of_openImmersion (pullback.fst _ _) (overlap X Y i j).locallyAffine⟩

def tripleFst (i j k : Index X Y) : tripleObj X Y i j k ⟶ overlap X Y i j :=
  ⟨pullback.fst _ _, isLocal_of_openImmersion _⟩

def tripleSnd (i j k : Index X Y) : tripleObj X Y i j k ⟶ overlap X Y i k :=
  ⟨pullback.snd _ _, isLocal_of_openImmersion _⟩

instance (i j k : Index X Y) : SheafedSpace.IsOpenImmersion (tripleFst X Y i j k).toHom := by
  change SheafedSpace.IsOpenImmersion (pullback.fst _ _)
  infer_instance

@[reassoc] theorem triple_condition (i j k : Index X Y) :
    tripleFst X Y i j k ≫ inclusion X Y i j = tripleSnd X Y i j k ≫ inclusion X Y i k :=
  Hom.ext pullback.condition

/-- The rotated first overlap map factors through the genuine target open. -/
def tripleFirst (i j k : Index X Y) : tripleObj X Y i j k ⟶ overlap X Y j k :=
  factorOpen (inclusion X Y j k) (tripleFst X Y i j k ≫ toChart X Y i j) (by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨_, ?_⟩, rfl⟩
    have hl : (tripleFst X Y i j k ≫ toChart X Y i j) ≫ left X Y j =
        tripleSnd X Y i j k ≫ inclusion X Y i k ≫ left X Y i := by
      rw [Category.assoc, toChart_left, ← Category.assoc, triple_condition, Category.assoc]
    have hr : (tripleFst X Y i j k ≫ toChart X Y i j) ≫ right X Y j =
        tripleSnd X Y i j k ≫ inclusion X Y i k ≫ right X Y i := by
      rw [Category.assoc, toChart_right, ← Category.assoc, triple_condition, Category.assoc]
    constructor
    · change (((tripleFst X Y i j k ≫ toChart X Y i j) ≫ left X Y j).toHom.hom.base p) ∈ k.1.val
      rw [hl]
      exact ((tripleSnd X Y i j k).toHom.hom.base p).property.1
    · change (((tripleFst X Y i j k ≫ toChart X Y i j) ≫ right X Y j).toHom.hom.base p) ∈ k.2.val
      rw [hr]
      exact ((tripleSnd X Y i j k).toHom.hom.base p).property.2)

@[simp] theorem tripleFirst_inclusion (i j k : Index X Y) :
    tripleFirst X Y i j k ≫ inclusion X Y j k = tripleFst X Y i j k ≫ toChart X Y i j :=
  factorOpen_fac _ _ _

/-- Cyclic rotation of a threefold overlap, derived by the pullback universal property. -/
def tripleMap (i j k : Index X Y) : tripleObj X Y i j k ⟶ tripleObj X Y j k i := by
  let a := tripleFirst X Y i j k
  let b := tripleFst X Y i j k ≫ transition X Y i j
  have hab : a ≫ inclusion X Y j k = b ≫ inclusion X Y j i := by
    dsimp only [a, b]
    rw [tripleFirst_inclusion, Category.assoc, transition_inclusion]
  let t := pullback.lift a.toHom b.toHom (congrArg Hom.toHom hab)
  refine ⟨t, ?_⟩
  apply isLocal_of_comp_open t (pullback.snd (inclusion X Y j k).toHom (inclusion X Y j i).toHom)
  change IsLocal (pullback.lift a.toHom b.toHom _ ≫ pullback.snd _ _)
  rw [pullback.lift_snd]
  exact b.isLocal

@[simp, reassoc] theorem tripleMap_fst (i j k : Index X Y) :
    tripleMap X Y i j k ≫ tripleFst X Y j k i = tripleFirst X Y i j k :=
  Hom.ext (pullback.lift_fst _ _ _)

@[simp, reassoc] theorem tripleMap_snd (i j k : Index X Y) :
    tripleMap X Y i j k ≫ tripleSnd X Y j k i = tripleFst X Y i j k ≫ transition X Y i j :=
  Hom.ext (pullback.lift_snd _ _ _)

@[simp, reassoc] theorem tripleMap_left (i j k : Index X Y) :
    tripleMap X Y i j k ≫ tripleFst X Y j k i ≫ inclusion X Y j k ≫ left X Y j =
      tripleFst X Y i j k ≫ inclusion X Y i j ≫ left X Y i := by
  rw [tripleMap_fst_assoc, ← Category.assoc, tripleFirst_inclusion, Category.assoc, toChart_left]

@[simp, reassoc] theorem tripleMap_right (i j k : Index X Y) :
    tripleMap X Y i j k ≫ tripleFst X Y j k i ≫ inclusion X Y j k ≫ right X Y j =
      tripleFst X Y i j k ≫ inclusion X Y i j ≫ right X Y i := by
  rw [tripleMap_fst_assoc, ← Category.assoc, tripleFirst_inclusion, Category.assoc, toChart_right]

/-- All triple-overlap cocycles, including repeated indices, follow from the
two coordinate equations and open-immersion cancellation. -/
theorem tripleMap_cocycle (i j k : Index X Y) :
    tripleMap X Y i j k ≫ tripleMap X Y j k i ≫ tripleMap X Y k i j = 𝟙 _ := by
  apply (cancel_mono (tripleFst X Y i j k)).mp
  apply (cancel_mono (inclusion X Y i j)).mp
  apply hom_ext X Y i <;> simp only [Category.assoc, tripleMap_left, tripleMap_right, Category.id_comp]

/-- Genuine native gluing data for the product atlas. -/
def data : SheafedSpace.GlueData PointedCommMonCat.{u} where
  J := Index X Y
  U i := (obj X Y i).toSheafedSpace
  V ij := (overlap X Y ij.1 ij.2).toSheafedSpace
  f i j := (inclusion X Y i j).toHom
  f_id _ := inferInstance
  t i j := (transition X Y i j).toHom
  t_id i := congrArg Hom.toHom (transition_self X Y i)
  t' i j k := (tripleMap X Y i j k).toHom
  t_fac i j k := congrArg Hom.toHom (tripleMap_snd X Y i j k)
  cocycle i j k := congrArg Hom.toHom (tripleMap_cocycle X Y i j k)
  f_open := by infer_instance

/-- The product is the actual native gluing of the constructed product atlas. -/
def glued : Scheme.{u} := Scheme.glue (data X Y) (fun i => (obj X Y i).locallyAffine)

def chart (i : Index X Y) : obj X Y i ⟶ glued X Y :=
  glueι (data X Y) (fun i => (obj X Y i).locallyAffine) i

instance (i : Index X Y) : SheafedSpace.IsOpenImmersion (chart X Y i).toHom := by
  unfold chart
  infer_instance

def fst : glued X Y ⟶ X :=
  glueDesc (data X Y) (fun i => (obj X Y i).locallyAffine) (left X Y)
    (fun i j => congrArg Hom.toHom (transition_left X Y i j).symm)

def snd : glued X Y ⟶ Y :=
  glueDesc (data X Y) (fun i => (obj X Y i).locallyAffine) (right X Y)
    (fun i j => congrArg Hom.toHom (transition_right X Y i j).symm)

@[simp, reassoc] theorem chart_fst (i : Index X Y) : chart X Y i ≫ fst X Y = left X Y i :=
  glueι_desc (data X Y) (fun i => (obj X Y i).locallyAffine) (left X Y)
    (fun i j => congrArg Hom.toHom (transition_left X Y i j).symm) i

@[simp, reassoc] theorem chart_snd (i : Index X Y) : chart X Y i ≫ snd X Y = right X Y i :=
  glueι_desc (data X Y) (fun i => (obj X Y i).locallyAffine) (right X Y)
    (fun i j => congrArg Hom.toHom (transition_right X Y i j).symm) i

theorem chart_cover (p : glued X Y) : ∃ i q, (chart X Y i).toHom.hom.base q = p :=
  glueι_jointly_surjective _ _ p

/-- The atlas identifies the two supplied overlap maps in the glued product. -/
theorem chart_overlap (i j : Index X Y) :
    inclusion X Y i j ≫ chart X Y i = toChart X Y i j ≫ chart X Y j := by
  rw [← transition_inclusion]
  apply Hom.ext
  exact (data X Y).toGlueData.glue_condition i j |>.symm.trans (Category.assoc _ _ _).symm

/-- Product chart images are exactly the simultaneous inverse images of their
factor chart opens. This controls maps from arbitrary sources. -/
theorem chart_range (i : Index X Y) : Set.range (chart X Y i).toHom.hom.base =
    {p | (fst X Y).toHom.hom.base p ∈ i.1.val ∧ (snd X Y).toHom.hom.base p ∈ i.2.val} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    have hl := congrArg (fun f => f.toHom.hom.base q) (chart_fst X Y i)
    have hr := congrArg (fun f => f.toHom.hom.base q) (chart_snd X Y i)
    exact ⟨hl.symm ▸ left_mem X Y i q, hr.symm ▸ right_mem X Y i q⟩
  · intro hp
    obtain ⟨j, q, rfl⟩ := chart_cover X Y p
    have hl := congrArg (fun f => f.toHom.hom.base q) (chart_fst X Y j)
    have hr := congrArg (fun f => f.toHom.hom.base q) (chart_snd X Y j)
    have hq : q ∈ overlapOpen X Y j i := by
      constructor
      · change (left X Y j).toHom.hom.base q ∈ i.1.val
        exact hl ▸ hp.1
      · change (right X Y j).toHom.hom.base q ∈ i.2.val
        exact hr ▸ hp.2
    let z : overlap X Y j i := ⟨q, hq⟩
    refine ⟨(toChart X Y j i).toHom.hom.base z, ?_⟩
    exact (congrArg (fun f => f.toHom.hom.base z) (chart_overlap X Y j i)).symm

section Source
variable {W : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y)

/-- The simultaneous inverse-image cover used to construct a product pairing. -/
def sourceOpen (i : Index X Y) : Opens W :=
  (Opens.map f.toHom.hom.base).obj i.1.val ⊓ (Opens.map g.toHom.hom.base).obj i.2.val

theorem source_cover (p : W) :
    ∃ i : Index X Y, ∃ q, (W.ofRestrict (sourceOpen X Y f g i)).toHom.hom.base q = p := by
  obtain ⟨i, hi, _⟩ := exists_chart_subset X ⊤ (f.toHom.hom.base p) trivial
  obtain ⟨j, hj, _⟩ := exists_chart_subset Y ⊤ (g.toHom.hom.base p) trivial
  exact ⟨⟨i, j⟩, ⟨p, hi, hj⟩, rfl⟩

/-- On each source open, its two component maps lift into the corresponding affine factors. -/
def sourceToChart (i : Index X Y) : W.restrict (sourceOpen X Y f g i) ⟶ obj X Y i :=
  pairToAffine
    (factorOpen (affineChart i.1) (W.ofRestrict (sourceOpen X Y f g i) ≫ f) (by
      rintro _ ⟨q, rfl⟩
      rw [affineChart_range]
      exact q.property.1))
    (factorOpen (affineChart i.2) (W.ofRestrict (sourceOpen X Y f g i) ≫ g) (by
      rintro _ ⟨q, rfl⟩
      rw [affineChart_range]
      exact q.property.2))

@[simp, reassoc] theorem sourceToChart_left (i : Index X Y) :
    sourceToChart X Y f g i ≫ left X Y i = W.ofRestrict (sourceOpen X Y f g i) ≫ f := by
  unfold sourceToChart left
  rw [← Category.assoc, pairToAffine_fst, factorOpen_fac]

@[simp, reassoc] theorem sourceToChart_right (i : Index X Y) :
    sourceToChart X Y f g i ≫ right X Y i = W.ofRestrict (sourceOpen X Y f g i) ≫ g := by
  unfold sourceToChart right
  rw [← Category.assoc, pairToAffine_snd, factorOpen_fac]

end Source

/-- The glued projections jointly determine every map, without any condition
on the source being affine, inhabited or separated. -/
theorem glued_hom_ext {W : Scheme.{u}} (f g : W ⟶ glued X Y)
    (hl : f ≫ fst X Y = g ≫ fst X Y) (hr : f ≫ snd X Y = g ≫ snd X Y) : f = g := by
  let U := sourceOpen X Y (f ≫ fst X Y) (f ≫ snd X Y)
  apply cover_hom_ext (fun i => W.restrict (U i)) W (fun i => W.ofRestrict (U i))
    (source_cover X Y (f ≫ fst X Y) (f ≫ snd X Y))
  intro i
  have hf : Set.range (W.ofRestrict (U i) ≫ f).toHom.hom.base ⊆ Set.range (chart X Y i).toHom.hom.base := by
    rintro _ ⟨q, rfl⟩
    rw [chart_range]
    exact q.property
  have hg : Set.range (W.ofRestrict (U i) ≫ g).toHom.hom.base ⊆ Set.range (chart X Y i).toHom.hom.base := by
    rintro _ ⟨q, rfl⟩
    rw [chart_range]
    constructor
    · change ((g ≫ fst X Y).toHom.hom.base q.val) ∈ i.1.val
      rw [← hl]
      exact q.property.1
    · change ((g ≫ snd X Y).toHom.hom.base q.val) ∈ i.2.val
      rw [← hr]
      exact q.property.2
  let a := factorOpen (chart X Y i) (W.ofRestrict (U i) ≫ f) hf
  let b := factorOpen (chart X Y i) (W.ofRestrict (U i) ≫ g) hg
  have hab : a = b := by
    apply hom_ext X Y i
    · rw [← chart_fst, ← Category.assoc, factorOpen_fac,
        ← Category.assoc, factorOpen_fac, Category.assoc, Category.assoc, hl]
    · rw [← chart_snd, ← Category.assoc, factorOpen_fac,
        ← Category.assoc, factorOpen_fac, Category.assoc, Category.assoc, hr]
  exact (factorOpen_fac _ _ hf).symm.trans
    ((congrArg (· ≫ chart X Y i) hab).trans (factorOpen_fac _ _ hg))

private theorem source_compatible {W : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y)
    (i j : Index X Y) :
    pullback.fst (W.ofRestrict (sourceOpen X Y f g i)).toHom (W.ofRestrict (sourceOpen X Y f g j)).toHom ≫
        (sourceToChart X Y f g i ≫ chart X Y i).toHom =
      pullback.snd (W.ofRestrict (sourceOpen X Y f g i)).toHom (W.ofRestrict (sourceOpen X Y f g j)).toHom ≫
        (sourceToChart X Y f g j ≫ chart X Y j).toHom := by
  let U := sourceOpen X Y f g
  let Z : Scheme.{u} := ⟨pullback (W.ofRestrict (U i)).toHom (W.ofRestrict (U j)).toHom,
    LocallyAffine.of_openImmersion (pullback.fst _ _) (W.restrict (U i)).locallyAffine⟩
  let a : Z ⟶ W.restrict (U i) := ⟨pullback.fst _ _, isLocal_of_openImmersion _⟩
  let b : Z ⟶ W.restrict (U j) := ⟨pullback.snd _ _, isLocal_of_openImmersion _⟩
  have hab : a ≫ W.ofRestrict (U i) = b ≫ W.ofRestrict (U j) := Hom.ext pullback.condition
  apply congrArg Hom.toHom (glued_hom_ext X Y
    (a ≫ sourceToChart X Y f g i ≫ chart X Y i)
    (b ≫ sourceToChart X Y f g j ≫ chart X Y j) ?_ ?_)
  · simpa only [Category.assoc, chart_fst, sourceToChart_left] using congrArg (· ≫ f) hab
  · simpa only [Category.assoc, chart_snd, sourceToChart_right] using congrArg (· ≫ g) hab

/-- Universal pairing is constructed by descent on the simultaneous inverse-image cover. -/
def pair {W : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) : W ⟶ glued X Y :=
  coverDesc (fun i => W.restrict (sourceOpen X Y f g i)) W
    (fun i => W.ofRestrict (sourceOpen X Y f g i)) (source_cover X Y f g)
    (fun i => sourceToChart X Y f g i ≫ chart X Y i) (source_compatible X Y f g)

@[simp] theorem source_pair {W : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) (i : Index X Y) :
    W.ofRestrict (sourceOpen X Y f g i) ≫ pair X Y f g = sourceToChart X Y f g i ≫ chart X Y i :=
  coverDesc_chart _ _ _ _ _ _ i

@[simp] theorem pair_fst {W : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) : pair X Y f g ≫ fst X Y = f := by
  apply cover_hom_ext (fun i => W.restrict (sourceOpen X Y f g i)) W
    (fun i => W.ofRestrict (sourceOpen X Y f g i)) (source_cover X Y f g)
  intro i
  rw [← Category.assoc, source_pair, Category.assoc, chart_fst, sourceToChart_left]

@[simp] theorem pair_snd {W : Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) : pair X Y f g ≫ snd X Y = g := by
  apply cover_hom_ext (fun i => W.restrict (sourceOpen X Y f g i)) W
    (fun i => W.ofRestrict (sourceOpen X Y f g i)) (source_cover X Y f g)
  intro i
  rw [← Category.assoc, source_pair, Category.assoc, chart_snd, sourceToChart_right]

/-- The actual glued product satisfies the full categorical universal property. -/
def isLimit : IsLimit (BinaryFan.mk (fst X Y) (snd X Y)) :=
  BinaryFan.isLimitMk (fun s => pair X Y s.fst s.snd)
    (fun _ => pair_fst X Y _ _) (fun _ => pair_snd X Y _ _)
    (fun s m h₁ h₂ => glued_hom_ext X Y m (pair X Y s.fst s.snd)
      (h₁.trans (pair_fst X Y _ _).symm) (h₂.trans (pair_snd X Y _ _).symm))

end ProductAtlas

/-- Intrinsic pointed monoid schemes have binary products, constructed by actual atlas gluing. -/
instance hasBinaryProduct (X Y : Scheme.{u}) : HasBinaryProduct X Y :=
  ⟨⟨_, ProductAtlas.isLimit X Y⟩⟩

instance hasBinaryProducts : HasBinaryProducts Scheme.{u} := hasBinaryProducts_of_hasLimit_pair _

instance hasTerminal : HasTerminal Scheme.{u} := by
  let h (X : Scheme.{u}) : Unique (X ⟶ baseScheme) := ⟨⟨toBase X⟩, fun _ => baseScheme_hom_ext _ _⟩
  exact hasTerminal_of_unique baseScheme

end PointedMonoidScheme.Scheme

namespace PointedMonoidAtlasExtension.ProductPreservation
open PointedMonoidScheme.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X Y : PointedMonoidScheme.Scheme.{u})

/-- Extended product chart equations use the genuine affine product projections. -/
@[simp, reassoc] theorem chart_fst (i : ProductAtlas.Index X Y) :
    map (ProductAtlas.chart X Y i) ≫ map (ProductAtlas.fst X Y) =
      map (affineProductFst i.1.monoid i.2.monoid) ≫ map (affineChart i.1) := by
  rw [← map_comp, ProductAtlas.chart_fst]
  exact map_comp _ _

@[simp, reassoc] theorem chart_snd (i : ProductAtlas.Index X Y) :
    map (ProductAtlas.chart X Y i) ≫ map (ProductAtlas.snd X Y) =
      map (affineProductSnd i.1.monoid i.2.monoid) ≫ map (affineChart i.2) := by
  rw [← map_comp, ProductAtlas.chart_snd]
  exact map_comp _ _

/-- Extended product chart images are characterized by the two ordinary coordinate images. -/
theorem chart_range (i : ProductAtlas.Index X Y) :
    Set.range (map (ProductAtlas.chart X Y i)) =
      {p | map (ProductAtlas.fst X Y) p ∈ Set.range (map (affineChart i.1)) ∧
        map (ProductAtlas.snd X Y) p ∈ Set.range (map (affineChart i.2))} := by
  rw [map_range, ProductAtlas.chart_range, map_range (affineChart i.1), affineChart_range,
    map_range (affineChart i.2), affineChart_range]
  ext p
  change ((ProductAtlas.fst X Y).toHom.hom.base (contraction _ p) ∈ i.1.val ∧
      (ProductAtlas.snd X Y).toHom.hom.base (contraction _ p) ∈ i.2.val) ↔
    (contraction X (map (ProductAtlas.fst X Y) p) ∈ i.1.val ∧
      contraction Y (map (ProductAtlas.snd X Y) p) ∈ i.2.val)
  rw [contraction_natural, contraction_natural]

section Source
variable {W : AlgebraicGeometry.Scheme.{u}} (f : W ⟶ extension X) (g : W ⟶ extension Y)

def sourceOpen (i : ProductAtlas.Index X Y) : W.Opens :=
  f ⁻¹ᵁ (map (affineChart i.1)).opensRange ⊓ g ⁻¹ᵁ (map (affineChart i.2)).opensRange

/-- Ordinary sources are covered by simultaneous inverse images of the extended affine charts. -/
def sourceCover : W.OpenCover where
  I₀ := ProductAtlas.Index X Y
  X i := (sourceOpen X Y f g i).toScheme
  f i := (sourceOpen X Y f g i).ι
  mem₀ := by
    rw [AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro p
    obtain ⟨i, hi, _⟩ := exists_chart_subset X ⊤ (contraction X (f p)) trivial
    obtain ⟨j, hj, _⟩ := exists_chart_subset Y ⊤ (contraction Y (g p)) trivial
    have hfi : f p ∈ Set.range (map (affineChart i)) := by
      rw [map_range, affineChart_range]
      exact hi
    have hgj : g p ∈ Set.range (map (affineChart j)) := by
      rw [map_range, affineChart_range]
      exact hj
    exact ⟨(i, j), ⟨p, hfi, hgj⟩, rfl⟩

/-- Local ordinary coordinate maps into the two extended affine factors. -/
def leftLift (i : ProductAtlas.Index X Y) : (sourceOpen X Y f g i).toScheme ⟶ extension (affine i.1.monoid) :=
  AlgebraicGeometry.IsOpenImmersion.lift (map (affineChart i.1)) ((sourceOpen X Y f g i).ι ≫ f) (by
    rintro _ ⟨p, rfl⟩
    exact p.property.1)

def rightLift (i : ProductAtlas.Index X Y) : (sourceOpen X Y f g i).toScheme ⟶ extension (affine i.2.monoid) :=
  AlgebraicGeometry.IsOpenImmersion.lift (map (affineChart i.2)) ((sourceOpen X Y f g i).ι ≫ g) (by
    rintro _ ⟨p, rfl⟩
    exact p.property.2)

/-- The checked extended affine product supplies each local ordinary pairing. -/
def sourceToChart (i : ProductAtlas.Index X Y) :
    (sourceOpen X Y f g i).toScheme ⟶ extension (ProductAtlas.obj X Y i) :=
  (extendedAffineProductIsLimit i.1.monoid i.2.monoid).lift
    (BinaryFan.mk (leftLift X Y f g i) (rightLift X Y f g i))

@[simp, reassoc] theorem sourceToChart_fst (i : ProductAtlas.Index X Y) :
    sourceToChart X Y f g i ≫ map (ProductAtlas.chart X Y i) ≫ map (ProductAtlas.fst X Y) =
      (sourceOpen X Y f g i).ι ≫ f := by
  rw [chart_fst, ← Category.assoc]
  have h := (extendedAffineProductIsLimit i.1.monoid i.2.monoid).fac
    (BinaryFan.mk (leftLift X Y f g i) (rightLift X Y f g i)) ⟨WalkingPair.left⟩
  change sourceToChart X Y f g i ≫ map (affineProductFst i.1.monoid i.2.monoid) = leftLift X Y f g i at h
  rw [h]
  exact AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _

@[simp, reassoc] theorem sourceToChart_snd (i : ProductAtlas.Index X Y) :
    sourceToChart X Y f g i ≫ map (ProductAtlas.chart X Y i) ≫ map (ProductAtlas.snd X Y) =
      (sourceOpen X Y f g i).ι ≫ g := by
  rw [chart_snd, ← Category.assoc]
  have h := (extendedAffineProductIsLimit i.1.monoid i.2.monoid).fac
    (BinaryFan.mk (leftLift X Y f g i) (rightLift X Y f g i)) ⟨WalkingPair.right⟩
  change sourceToChart X Y f g i ≫ map (affineProductSnd i.1.monoid i.2.monoid) = rightLift X Y f g i at h
  rw [h]
  exact AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _

end Source
/-- Equality of ordinary maps into the extended product is determined by the
two projections, using the derived chart-image formula. -/
theorem hom_ext {W : AlgebraicGeometry.Scheme.{u}} (f g : W ⟶ extension (ProductAtlas.glued X Y))
    (hl : f ≫ map (ProductAtlas.fst X Y) = g ≫ map (ProductAtlas.fst X Y))
    (hr : f ≫ map (ProductAtlas.snd X Y) = g ≫ map (ProductAtlas.snd X Y)) : f = g := by
  let C := sourceCover X Y (f ≫ map (ProductAtlas.fst X Y)) (f ≫ map (ProductAtlas.snd X Y))
  apply C.hom_ext
  intro i
  have hf : Set.range (C.f i ≫ f) ⊆ Set.range (map (ProductAtlas.chart X Y i)) := by
    rintro _ ⟨p, rfl⟩
    rw [chart_range]
    exact p.property
  have hg : Set.range (C.f i ≫ g) ⊆ Set.range (map (ProductAtlas.chart X Y i)) := by
    rintro _ ⟨p, rfl⟩
    rw [chart_range]
    constructor
    · change (g ≫ map (ProductAtlas.fst X Y)) p.val ∈ Set.range (map (affineChart i.1))
      rw [← hl]
      exact p.property.1
    · change (g ≫ map (ProductAtlas.snd X Y)) p.val ∈ Set.range (map (affineChart i.2))
      rw [← hr]
      exact p.property.2
  let a := AlgebraicGeometry.IsOpenImmersion.lift (map (ProductAtlas.chart X Y i)) (C.f i ≫ f) hf
  let b := AlgebraicGeometry.IsOpenImmersion.lift (map (ProductAtlas.chart X Y i)) (C.f i ≫ g) hg
  have hab : a = b := by
    apply (extendedAffineProductIsLimit i.1.monoid i.2.monoid).hom_ext
    rintro ⟨j⟩
    cases j
    · change a ≫ map (affineProductFst i.1.monoid i.2.monoid) = b ≫ map (affineProductFst i.1.monoid i.2.monoid)
      apply (cancel_mono (map (affineChart i.1))).mp
      rw [Category.assoc, Category.assoc, ← chart_fst,
        ← Category.assoc, AlgebraicGeometry.IsOpenImmersion.lift_fac,
        ← Category.assoc, AlgebraicGeometry.IsOpenImmersion.lift_fac,
        Category.assoc, Category.assoc, hl]
    · change a ≫ map (affineProductSnd i.1.monoid i.2.monoid) = b ≫ map (affineProductSnd i.1.monoid i.2.monoid)
      apply (cancel_mono (map (affineChart i.2))).mp
      rw [Category.assoc, Category.assoc, ← chart_snd,
        ← Category.assoc, AlgebraicGeometry.IsOpenImmersion.lift_fac,
        ← Category.assoc, AlgebraicGeometry.IsOpenImmersion.lift_fac,
        Category.assoc, Category.assoc, hr]
  exact (AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ hf).symm.trans
    ((congrArg (· ≫ map (ProductAtlas.chart X Y i)) hab).trans
      (AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ hg))

private theorem source_compatible {W : AlgebraicGeometry.Scheme.{u}}
    (f : W ⟶ extension X) (g : W ⟶ extension Y) (i j : ProductAtlas.Index X Y) :
    pullback.fst ((sourceCover X Y f g).f i) ((sourceCover X Y f g).f j) ≫
        sourceToChart X Y f g i ≫ map (ProductAtlas.chart X Y i) =
      pullback.snd ((sourceCover X Y f g).f i) ((sourceCover X Y f g).f j) ≫
        sourceToChart X Y f g j ≫ map (ProductAtlas.chart X Y j) := by
  apply hom_ext X Y
  · simp only [Category.assoc, sourceToChart_fst]
    exact pullback.condition_assoc (f := (sourceCover X Y f g).f i) (g := (sourceCover X Y f g).f j) f
  · simp only [Category.assoc, sourceToChart_snd]
    exact pullback.condition_assoc (f := (sourceCover X Y f g).f i) (g := (sourceCover X Y f g).f j) g

/-- Ordinary product pairing is derived by genuine open-cover descent. -/
def pair {W : AlgebraicGeometry.Scheme.{u}} (f : W ⟶ extension X) (g : W ⟶ extension Y) :
    W ⟶ extension (ProductAtlas.glued X Y) :=
  (sourceCover X Y f g).glueMorphisms
    (fun i => sourceToChart X Y f g i ≫ map (ProductAtlas.chart X Y i)) (source_compatible X Y f g)

@[simp] theorem source_pair {W : AlgebraicGeometry.Scheme.{u}}
    (f : W ⟶ extension X) (g : W ⟶ extension Y) (i : ProductAtlas.Index X Y) :
    (sourceCover X Y f g).f i ≫ pair X Y f g = sourceToChart X Y f g i ≫ map (ProductAtlas.chart X Y i) :=
  (sourceCover X Y f g).ι_glueMorphisms _ _ i

@[simp] theorem pair_fst {W : AlgebraicGeometry.Scheme.{u}} (f : W ⟶ extension X) (g : W ⟶ extension Y) :
    pair X Y f g ≫ map (ProductAtlas.fst X Y) = f := by
  apply (sourceCover X Y f g).hom_ext
  intro i
  rw [← Category.assoc, source_pair, Category.assoc, sourceToChart_fst]
  rfl

@[simp] theorem pair_snd {W : AlgebraicGeometry.Scheme.{u}} (f : W ⟶ extension X) (g : W ⟶ extension Y) :
    pair X Y f g ≫ map (ProductAtlas.snd X Y) = g := by
  apply (sourceCover X Y f g).hom_ext
  intro i
  rw [← Category.assoc, source_pair, Category.assoc, sourceToChart_snd]
  rfl

/-- Ring extension preserves the product cone of arbitrary intrinsic schemes. -/
def isLimit : IsLimit (BinaryFan.mk (map (ProductAtlas.fst X Y)) (map (ProductAtlas.snd X Y))) :=
  BinaryFan.isLimitMk (fun s => pair X Y s.fst s.snd)
    (fun _ => pair_fst X Y _ _) (fun _ => pair_snd X Y _ _)
    (fun s m h₁ h₂ => hom_ext X Y m (pair X Y s.fst s.snd)
      (h₁.trans (pair_fst X Y _ _).symm) (h₂.trans (pair_snd X Y _ _).symm))

end PointedMonoidAtlasExtension.ProductPreservation


namespace PointedMonoidAtlasExtension
open PointedMonoidScheme.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Binary-product preservation is a property of the existing global functor. -/
instance extensionPreservesBinaryProduct (X Y : PointedMonoidScheme.Scheme.{u}) :
    PreservesLimit (CategoryTheory.Limits.pair X Y) extensionFunctor :=
  preservesLimit_of_preserves_limit_cone (ProductAtlas.isLimit X Y)
    ((isLimitMapConeBinaryFanEquiv extensionFunctor (ProductAtlas.fst X Y) (ProductAtlas.snd X Y)).symm
      (ProductPreservation.isLimit X Y))

/-- Terminal-object preservation follows from the constructed Spec Z comparison. -/
instance extensionPreservesTerminal :
    PreservesLimit (Functor.empty.{0} PointedMonoidScheme.Scheme.{u}) extensionFunctor :=
  preservesLimit_of_preserves_limit_cone baseSchemeIsTerminal
    ((isLimitMapConeEmptyConeEquiv extensionFunctor baseScheme).symm
      (AlgebraicGeometry.specULiftZIsTerminal.ofIso baseComparison.symm))

/-- The canonical categorical product comparison is an isomorphism for all schemes. -/
def productComparisonIso (X Y : PointedMonoidScheme.Scheme.{u}) :
    extension (X ⨯ Y) ≅ extension X ⨯ extension Y := asIso (prodComparison extensionFunctor X Y)

@[simp] theorem productComparisonIso_fst (X Y : PointedMonoidScheme.Scheme.{u}) :
    (productComparisonIso X Y).hom ≫ prod.fst = map (prod.fst : X ⨯ Y ⟶ X) :=
  prodComparison_fst _ _ _

@[simp] theorem productComparisonIso_snd (X Y : PointedMonoidScheme.Scheme.{u}) :
    (productComparisonIso X Y).hom ≫ prod.snd = map (prod.snd : X ⨯ Y ⟶ Y) :=
  prodComparison_snd _ _ _

/-- The canonical product comparisons are natural in both intrinsic maps. -/
theorem productComparisonIso_natural {X Y X' Y' : PointedMonoidScheme.Scheme.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    map (prod.map f g) ≫ (productComparisonIso X' Y').hom =
      (productComparisonIso X Y).hom ≫ prod.map (map f) (map g) :=
  prodComparison_natural extensionFunctor f g

/-- Structural maps to Spec Z are the unique maps to the recovered ordinary base. -/
def toIntegerBase (X : PointedMonoidScheme.Scheme.{u}) :
    extension X ⟶ Spec (CommRingCat.of (ULift.{u} ℤ)) := map (toBase X) ≫ baseComparison.hom

/-- The preserved product is the actual fiber product over Spec Z. -/
theorem product_over_integers (X Y : PointedMonoidScheme.Scheme.{u}) :
    IsPullback (map (ProductAtlas.fst X Y)) (map (ProductAtlas.snd X Y))
      (toIntegerBase X) (toIntegerBase Y) := by
  convert IsPullback.of_is_product' (ProductPreservation.isLimit X Y)
    AlgebraicGeometry.specULiftZIsTerminal using 1
  · exact AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _
  · exact AlgebraicGeometry.specULiftZIsTerminal.hom_ext _ _

end PointedMonoidAtlasExtension

namespace PointedMonoidAtlasExtension
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Product pairing commutes with ring extension under the canonical comparison. -/
theorem map_pairing {W X Y : PointedMonoidScheme.Scheme.{u}} (f : W ⟶ X) (g : W ⟶ Y) :
    map (prod.lift f g) ≫ (productComparisonIso X Y).hom = prod.lift (map f) (map g) := by
  apply prod.hom_ext
  · rw [Category.assoc, productComparisonIso_fst, ← map_comp, prod.lift_fst, prod.lift_fst]
  · rw [Category.assoc, productComparisonIso_snd, ← map_comp, prod.lift_snd, prod.lift_snd]

end PointedMonoidAtlasExtension

namespace PointedMonoidAtlasExtension
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The tensor-spectrum recovery identifies its left projection with the
extended intrinsic product projection. -/
theorem affineProductComparison_fst (A B : PointedCommMonCat.{u}) :
    (affineProductComparison A B).hom ≫ AlgebraicGeometry.Scheme.Spec.map
      (CommRingCat.coproductCocone (PointedMonoidAlgebra.extensionFunctor.obj A)
        (PointedMonoidAlgebra.extensionFunctor.obj B)).inl.op =
      map (PointedMonoidScheme.Scheme.affineProductFst A B) ≫ (affineComparison A).hom := by
  have h : (CommRingCat.coproductCocone (PointedMonoidAlgebra.extensionFunctor.obj A)
      (PointedMonoidAlgebra.extensionFunctor.obj B)).inl ≫ (coproductTensorIso A B).inv =
      PointedMonoidAlgebra.extensionFunctor.map (coprod.inl : A ⟶ A ⨿ B) := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      CommRingCat.coproductCocone_inl, CommRingCat.coproductCocone_inr] using
      (congrArg (· ≫ (coproductTensorIso A B).inv) (coproductTensorIso_inl A B)).symm
  change ((affineComparison (A ⨿ B)).hom ≫ AlgebraicGeometry.Scheme.Spec.map
    (coproductTensorIso A B).inv.op) ≫ _ = _
  rw [Category.assoc, ← AlgebraicGeometry.Scheme.Spec.map_comp]
  change (affineComparison (A ⨿ B)).hom ≫ AlgebraicGeometry.Scheme.Spec.map (_ ≫ _).op = _
  simp only [Quiver.Hom.unop_op] at *
  rw [h]
  exact (affineComparison_natural (coprod.inl : A ⟶ A ⨿ B)).symm

/-- The tensor-spectrum recovery identifies its right projection. -/
theorem affineProductComparison_snd (A B : PointedCommMonCat.{u}) :
    (affineProductComparison A B).hom ≫ AlgebraicGeometry.Scheme.Spec.map
      (CommRingCat.coproductCocone (PointedMonoidAlgebra.extensionFunctor.obj A)
        (PointedMonoidAlgebra.extensionFunctor.obj B)).inr.op =
      map (PointedMonoidScheme.Scheme.affineProductSnd A B) ≫ (affineComparison B).hom := by
  have h : (CommRingCat.coproductCocone (PointedMonoidAlgebra.extensionFunctor.obj A)
      (PointedMonoidAlgebra.extensionFunctor.obj B)).inr ≫ (coproductTensorIso A B).inv =
      PointedMonoidAlgebra.extensionFunctor.map (coprod.inr : B ⟶ A ⨿ B) := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      CommRingCat.coproductCocone_inl, CommRingCat.coproductCocone_inr] using
      (congrArg (· ≫ (coproductTensorIso A B).inv) (coproductTensorIso_inr A B)).symm
  change ((affineComparison (A ⨿ B)).hom ≫ AlgebraicGeometry.Scheme.Spec.map
    (coproductTensorIso A B).inv.op) ≫ _ = _
  rw [Category.assoc, ← AlgebraicGeometry.Scheme.Spec.map_comp]
  change (affineComparison (A ⨿ B)).hom ≫ AlgebraicGeometry.Scheme.Spec.map (_ ≫ _).op = _
  simp only [Quiver.Hom.unop_op] at *
  rw [h]
  exact (affineComparison_natural (coprod.inr : B ⟶ A ⨿ B)).symm

end PointedMonoidAtlasExtension
