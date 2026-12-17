import Applications.Geometry.BandGluing

/-! # Gluing band spaces with specified triple intersections -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace BandSpace

/-- A presentation of native gluing in which triple intersections are
explicit spaces with rotation maps. The range condition realizes the
intersection as a pullback both intrinsically and on band sheaves. -/
structure OpenAtlas (J : Type u) where
  chart : J → Space.{u}
  pair : J → J → Space.{u}
  triple : J → J → J → Space.{u}
  ι : ∀ i j, pair i j ⟶ chart i
  swap : ∀ i j, pair i j ⟶ pair j i
  left : ∀ i j k, triple i j k ⟶ pair i j
  right : ∀ i j k, triple i j k ⟶ pair i k
  rotate : ∀ i j k, triple i j k ⟶ triple j k i
  inclusion : ∀ i j, IsOpenImmersion (ι i j)
  diagonal : ∀ i, Set.range (ι i i).hom.hom.base = Set.univ
  identity : ∀ i, swap i i = 𝟙 _
  restriction : ∀ i j k, IsOpenImmersion (left i j k)
  square : ∀ i j k, left i j k ≫ ι i j = right i j k ≫ ι i k
  intersection : ∀ i j k, Set.range (left i j k).hom.hom.base =
    (ι i j).hom.hom.base ⁻¹' Set.range (ι i k).hom.hom.base
  compatibility : ∀ i j k, rotate i j k ≫ right j k i = left i j k ≫ swap i j
  cocycle : ∀ i j k, rotate i j k ≫ rotate j k i ≫ rotate k i j = 𝟙 _

namespace OpenAtlas
variable {J : Type u} (A : OpenAtlas J)
attribute [local instance] inclusion restriction

def tripleIsLimit (i j k : J) :
    IsLimit (PullbackCone.mk (A.left i j k) (A.right i j k) (A.square i j k)) :=
  openPullbackIsLimit _ _ _ _ (A.square i j k) (A.intersection i j k)

def nativeι (i j : J) : toBand.obj (A.pair i j) ⟶ toBand.obj (A.chart i) :=
  toBand.map (A.ι i j)

instance nativeι_open (i j : J) : SheafedSpace.IsOpenImmersion (A.nativeι i j) :=
  A.inclusion i j

instance nativeι_self_iso (i : J) : IsIso (A.nativeι i i) := by
  let : Epi (A.nativeι i i).hom.base := (TopCat.epi_iff_surjective _).mpr
    (Set.range_eq_univ.mp (A.diagonal i))
  exact SheafedSpace.IsOpenImmersion.to_iso _

def nativeTripleIsLimit (i j k : J) :
    IsLimit (PullbackCone.mk (toBand.map (A.left i j k)) (toBand.map (A.right i j k))
      (congrArg (fun f => toBand.map f) (A.square i j k))) := by
  letI : SheafedSpace.IsOpenImmersion (A.left i j k).toMap.toBand := A.restriction i j k
  letI : SheafedSpace.IsOpenImmersion (A.ι i k).toMap.toBand := A.inclusion i k
  exact nativeOpenPullbackIsLimit _ _ _ _
    (congrArg (fun f => toBand.map f) (A.square i j k)) (A.intersection i j k)

def tripleIso (i j k : J) :
    toBand.obj (A.triple i j k) ≅ pullback (A.nativeι i j) (A.nativeι i k) :=
  (A.nativeTripleIsLimit i j k).conePointUniqueUpToIso (pullback.isLimit _ _)

@[reassoc (attr := simp)] theorem tripleIso_fst (i j k : J) :
    (A.tripleIso i j k).hom ≫ pullback.fst _ _ = toBand.map (A.left i j k) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left

@[reassoc (attr := simp)] theorem tripleIso_snd (i j k : J) :
    (A.tripleIso i j k).hom ≫ pullback.snd _ _ = toBand.map (A.right i j k) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right

def rotation (i j k : J) :
    pullback (A.nativeι i j) (A.nativeι i k) ⟶ pullback (A.nativeι j k) (A.nativeι j i) :=
  (A.tripleIso i j k).inv ≫ toBand.map (A.rotate i j k) ≫ (A.tripleIso j k i).hom

theorem rotation_fac (i j k : J) :
    A.rotation i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ toBand.map (A.swap i j) := by
  apply (cancel_epi (A.tripleIso i j k).hom).mp
  simp only [rotation,Iso.hom_inv_id_assoc,Category.assoc,tripleIso_snd,tripleIso_fst_assoc]
  exact congrArg (fun f => toBand.map f) (A.compatibility i j k)

theorem rotation_cocycle (i j k : J) :
    A.rotation i j k ≫ A.rotation j k i ≫ A.rotation k i j = 𝟙 _ := by
  apply (cancel_epi (A.tripleIso i j k).hom).mp
  simp only [rotation,Iso.hom_inv_id_assoc,Category.assoc,Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, Category.assoc _ (toBand.map (A.rotate j k i)),
    ← Functor.map_comp, ← Functor.map_comp,A.cocycle,toBand.map_id,Category.id_comp]

def glueData : SheafedSpace.GlueData BandCat.{u} where
  J := J
  U i := toBand.obj (A.chart i)
  V ij := toBand.obj (A.pair ij.1 ij.2)
  f := A.nativeι
  t i j := toBand.map (A.swap i j)
  t_id i := by rw [A.identity,toBand.map_id]
  t' := A.rotation
  t_fac := A.rotation_fac
  cocycle := A.rotation_cocycle
  f_open := A.nativeι_open

end OpenAtlas
end BandSpace
