import Applications.Matroid.GroundIso
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Equivalence

/-! # Finite simple matroids and finite geometric lattices as groupoids -/

set_option autoImplicit false
set_option warningAsError true

open Set CategoryTheory
noncomputable section
universe u
namespace Applications.Matroid

namespace Geometric
variable {L K J : Type*} [CompleteLattice L] [CompleteLattice K] [CompleteLattice J]
  [Finite L] [IsAtomistic L] [IsUpperModularLattice L]
  [Finite K] [IsAtomistic K] [IsUpperModularLattice K]
  [Finite J] [IsAtomistic J] [IsUpperModularLattice J]

def atomIso (f : L ≃o K) : GroundIso (matroid L) (matroid K) where
  equiv := (Equiv.Set.univ (Atom L)).trans
    ((atomEquiv f).trans (Equiv.Set.univ (Atom K)).symm)
  indep X := by
    have h := relabel_indep (matroid L) (atomEquiv f) (Subtype.val '' X)
    rw [matroid_atomEquiv, image_image] at h
    rw [image_image]
    exact h

theorem atomIso_refl : atomIso (OrderIso.refl L) = GroundIso.refl _ := by
  apply GroundIso.ext
  intro x
  rfl

theorem atomIso_trans (f : L ≃o K) (g : K ≃o J) :
    atomIso (f.trans g) = (atomIso f).trans (atomIso g) := by
  apply GroundIso.ext
  intro x
  rfl

theorem flatsIso_natural (f : L ≃o K) :
    (flatsIso L).trans (atomIso f).flats = f.trans (flatsIso K) := by
  apply OrderIso.ext
  funext a
  apply GroundIso.flat_ext
  intro y
  obtain ⟨x, rfl⟩ := (atomIso f).equiv.surjective y
  exact ((atomIso f).mem_flats (flatsIso L a) x).trans (f.le_iff_le.symm)

end Geometric

namespace Flat
variable {α β : Type*} (M : _root_.Matroid α) [M.Finite] [IsSimple M]

def reconstructionIso : GroundIso M (simplify M) where
  equiv := (groundEquivAtoms M).trans (Equiv.Set.univ _).symm
  indep X := by
    rw [image_image]
    change (simplify M).Indep (groundEquivAtoms M '' X) ↔ _
    unfold simplify
    rw [reconstruct, relabel_indep, _root_.Matroid.comap_indep_iff,
      and_iff_left Subtype.val_injective.injOn]

variable {M} {N : _root_.Matroid β} [N.Finite] [IsSimple N]

theorem reconstruction_natural (f : GroundIso M N) :
    f.trans (reconstructionIso N) =
      (reconstructionIso M).trans (Geometric.atomIso f.flats) := by
  apply GroundIso.ext
  intro x
  exact Subtype.ext (Subtype.ext (f.flats_point x).symm)

theorem reconstruction_flats :
    (reconstructionIso M).flats = Geometric.flatsIso (Flat M) := by
  apply OrderIso.ext
  funext F
  apply GroundIso.flat_ext
  intro y
  obtain ⟨x, rfl⟩ := (reconstructionIso M).equiv.surjective y
  apply ((reconstructionIso M).mem_flats F x).trans
  change x.val ∈ carrier M F ↔ point M x ≤ F
  rw [le_iff, carrier_point, singleton_subset_iff]

end Flat

structure SimpleObject where
  ambient : Type u
  matroid : _root_.Matroid ambient
  [finite : matroid.Finite]
  [simple : IsSimple matroid]

attribute [instance] SimpleObject.finite SimpleObject.simple

structure GeometricObject where
  carrier : Type u
  [lattice : CompleteLattice carrier]
  [finite : Finite carrier]
  [atomistic : IsAtomistic carrier]
  [upper : IsUpperModularLattice carrier]

attribute [instance] GeometricObject.lattice GeometricObject.finite
  GeometricObject.atomistic GeometricObject.upper

instance : Groupoid.{u} SimpleObject.{u} where
  Hom M N := GroundIso M.matroid N.matroid
  id M := GroundIso.refl M.matroid
  comp f g := GroundIso.trans f g
  inv := GroundIso.symm
  id_comp _ := GroundIso.ext fun _ ↦ rfl
  comp_id _ := GroundIso.ext fun _ ↦ rfl
  assoc _ _ _ := GroundIso.ext fun _ ↦ rfl
  inv_comp f := GroundIso.ext fun _ ↦ f.equiv.apply_symm_apply _
  comp_inv f := GroundIso.ext fun _ ↦ f.equiv.symm_apply_apply _

instance : Groupoid.{u} GeometricObject.{u} where
  Hom L K := L.carrier ≃o K.carrier
  id L := OrderIso.refl L.carrier
  comp f g := OrderIso.trans f g
  inv := OrderIso.symm
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp f := OrderIso.ext (funext fun _ ↦ f.apply_symm_apply _)
  comp_inv f := OrderIso.ext (funext fun _ ↦ f.symm_apply_apply _)

def flatsFunctor : SimpleObject.{u} ⥤ GeometricObject.{u} where
  obj M := { carrier := Flat M.matroid }
  map f := GroundIso.flats f
  map_id _ := GroundIso.flats_refl
  map_comp f g := GroundIso.flats_trans f g

def atomsFunctor : GeometricObject.{u} ⥤ SimpleObject.{u} where
  obj L := { ambient := Geometric.Atom L.carrier, matroid := Geometric.matroid L.carrier }
  map f := Geometric.atomIso f
  map_id _ := Geometric.atomIso_refl
  map_comp f g := Geometric.atomIso_trans f g

def reconstructionUnit :
    𝟭 SimpleObject.{u} ≅ flatsFunctor ⋙ atomsFunctor :=
  NatIso.ofComponents (fun M ↦
    { hom := Flat.reconstructionIso M.matroid
      inv := (Flat.reconstructionIso M.matroid).symm
      hom_inv_id := Groupoid.comp_inv _
      inv_hom_id := Groupoid.inv_comp _ })
    (fun f ↦ Flat.reconstruction_natural f)

def flatsCounit :
    atomsFunctor ⋙ flatsFunctor ≅ 𝟭 GeometricObject.{u} :=
  (NatIso.ofComponents (F := 𝟭 GeometricObject.{u}) (G := atomsFunctor ⋙ flatsFunctor)
    (fun L ↦
      { hom := Geometric.flatsIso L.carrier
        inv := (Geometric.flatsIso L.carrier).symm
        hom_inv_id := Groupoid.comp_inv _
        inv_hom_id := Groupoid.inv_comp _ })
    (fun f ↦ (Geometric.flatsIso_natural f).symm)).symm

/-- The triangle uses the specified incidence map on the nose. -/
def geometricEquivalence : SimpleObject.{u} ≌ GeometricObject.{u} where
  functor := flatsFunctor
  inverse := atomsFunctor
  unitIso := reconstructionUnit
  counitIso := flatsCounit
  functor_unitIso_comp M := by
    change (Flat.reconstructionIso M.matroid).flats.trans
      (Geometric.flatsIso (Flat M.matroid)).symm = OrderIso.refl _
    rw [Flat.reconstruction_flats]
    exact OrderIso.ext (funext fun x ↦ (Geometric.flatsIso (Flat M.matroid)).symm_apply_apply x)

end Applications.Matroid
