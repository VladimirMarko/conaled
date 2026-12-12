import SquareKit.FiniteOverlap.ExtendedPentagon
import SquareKit.FiniteOverlap.PairTransport

/-! The completion unit and its three-arrow law. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace PentagonRotation
open CategoryTheory Bicategory SquareKit

def unitPad {B : Type} [Bicategory.{0,0} B] {w x y z : B}
    (a : w ⟶ x) (b : x ⟶ y) (c : y ⟶ z) :
    a ≫ (b ≫ c) ≅ a ≫ (b ≫ (c ≫ (𝟙 z ≫ 𝟙 z))) :=
  whiskerLeftIso a (whiskerLeftIso b ((ρ_ c).symm ≪≫ whiskerLeftIso c (λ_ (𝟙 z)).symm))

theorem rotate {C : Type} [Category C] {a b c : C} (f : a ≅ b) (g : b ≅ c) (h : a ≅ c)
    (e : f ≪≫ g = h) : f.symm = g ≪≫ h.symm := by
  rw [← e]
  simp

variable (d : IndexedPentagon.Quad) (x : d.E)

def start := (d.r01.map (d.c123.app (d.r34.obj x)) ≫ d.r01.map (d.c134.app x)) ≫ d.c014.app x

def finish := d.c012.app (d.r23.obj (d.r34.obj x)) ≫
  (d.c023.app (d.r34.obj x) ≫ (d.c034.app x ≫ (𝟙 _ ≫ 𝟙 _)))

def suffix : d.vertex0 x ≅ finish d x :=
  (α_ _ _ _) ≪≫ unitPad _ _ _

def left : start d x ≅ finish d x :=
  (α_ _ _ _) ≪≫ (d.edge01 x ≪≫ d.edge12 x).symm ≪≫ suffix d x

def right : start d x ≅ finish d x :=
  (α_ _ _ _) ≪≫ d.edge23 x ≪≫ (d.edge04 x ≪≫ d.edge43 x).symm ≪≫ suffix d x

theorem coherent (hd : d.Coherent) : left d x = right d x := by
  have h := rotate (d.edge01 x ≪≫ d.edge12 x) (d.edge23 x)
    (d.edge04 x ≪≫ d.edge43 x) (by simpa only [IndexedPentagon.Quad.longRoute, IndexedPentagon.Quad.shortRoute, Iso.trans_assoc] using hd x)
  dsimp only [left, right]
  rw [h]
  simp only [Iso.trans_assoc]

end PentagonRotation

namespace IndexedCompletionUnit
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open FiniteHigherCell IndexedMapTriple
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (F : Diagram (Finset α))
  {V W U : Finset α} (h : V < W) (k : W < U)

theorem pointPair_component (x : F.fiber U) (p : V) :
    appIso (pointPair F h k p) x =
      (NormalizedAssociator.normalizedComponent F
        (Finset.singleton_subset_iff.mpr p.property) h k x).symm := by
  have e := TripleNaturality.component_eq _ _ _ _ _ _ _ _ _ _
    (NormalizedAssociator.associativity F
      (Finset.singleton_subset_iff.mpr p.property) h k) x
  exact congrArg Iso.symm e.symm

variable {X : Finset α} (l : U < X)
def unitQuad (p : V) :=
  (NormalizedPentagon.extension F (Finset.singleton_subset_iff.mpr p.property) h k l).quad

theorem unitQuad_coherent (p : V) : (unitQuad F h k l p).Coherent :=
  NormalizedPentagon.coherent F h k l (Finset.singleton_subset_iff.mpr p.property)

end IndexedCompletionUnit

namespace UnitTripleStructure
open CategoryTheory Bicategory SquareKit
variable {B : Type} [Bicategory.{0,0} B] {w x y z : B}

def targetPad (a : w ⟶ x) (b : x ⟶ y) (c : y ⟶ z) :
    (a ≫ (b ≫ 𝟙 y)) ≫ (c ≫ 𝟙 z) ≅ a ≫ (b ≫ (c ≫ (𝟙 z ≫ 𝟙 z))) :=
  (α_ _ _ _) ≪≫ whiskerLeftIso a
    (whiskerRightIso (ρ_ b) (c ≫ 𝟙 z) ≪≫ whiskerLeftIso b (whiskerLeftIso c (λ_ (𝟙 z)).symm))

theorem targetPad_formula (a : w ⟶ x) (b : x ⟶ y) (c : y ⟶ z) :
    (α_ _ _ _) ≪≫ whiskerLeftIso a ((α_ _ _ _) ≪≫ whiskerLeftIso b (
      (α_ (𝟙 y) c (𝟙 z)).symm ≪≫ whiskerRightIso ((ρ_ c) ≪≫ (λ_ c).symm).symm (𝟙 z) ≪≫
      (α_ _ _ _) ≪≫ whiskerLeftIso c (Iso.refl (𝟙 z ≫ 𝟙 z)))) = targetPad a b c := by
  apply Iso.ext
  dsimp +instances [targetPad]
  bicategory

variable (d : IndexedPentagon.Quad) (t : d.E)
set_option quotPrecheck false
local notation "a" => d.c012.app (d.r23.obj (d.r34.obj t))
local notation "b" => d.c023.app (d.r34.obj t)
local notation "c" => d.c034.app t
local notation "f" => d.r01.map (d.c123.app (d.r34.obj t))
local notation "g" => d.r01.map (d.c134.app t)
local notation "e" => d.c014.app t

def leftStart : PentagonRotation.start d t ≅ (a ≫ (b ≫ 𝟙 _)) ≫ (c ≫ 𝟙 _) :=
  (α_ f g e) ≪≫ whiskerLeftIso f
    ((d.a0134 t).symm ≪≫ whiskerLeftIso (d.c013.app (d.r34.obj t)) (ρ_ c).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso
      ((d.a0123 (d.r34.obj t)).symm ≪≫ whiskerLeftIso a (ρ_ b).symm) (c ≫ 𝟙 _)

def left : PentagonRotation.start d t ≅ PentagonRotation.finish d t :=
  leftStart d t ≪≫ targetPad a b c

theorem left_eq : left d t = PentagonRotation.left d t := by
  apply Iso.ext
  dsimp +instances [left, leftStart, targetPad, PentagonRotation.left, PentagonRotation.suffix,
    PentagonRotation.unitPad, IndexedPentagon.Quad.edge01, IndexedPentagon.Quad.edge12]
  bicategory

end UnitTripleStructure

namespace IndexedCompletionUnit
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open FiniteHigherCell IndexedMapTriple IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (F : Diagram (Finset α))
  {V W U X : Finset α} (h : V < W) (k : W < U) (l : U < X)

theorem completion_assoc (x : (completion F).fiber X) :
    TripleComponent.component _ _ _ _ _ _ _ _ _ _ ((completion F).associativity h k l) x =
      Iso.refl (𝟙 (((completion F).restriction (lt_trans h (lt_trans k l))).obj x) ≫ 𝟙 _) :=
  AtomicIndexedDiagram.component_identity (fun p => F.fiber {p}) h k l x

theorem target_component (x : F.fiber X) (p : V) :
    (targetComparison (pairs F) h k l x).hom p =
      (UnitTripleStructure.targetPad
        ((pointComparison F h p).hom.app ((F.restriction k).obj ((F.restriction l).obj x)))
        ((pointComparison F k ⟨p.val, h.le p.property⟩).hom.app ((F.restriction l).obj x))
        ((pointComparison F l ⟨p.val, k.le (h.le p.property)⟩).hom.app x)).hom := by
  dsimp only [targetComparison]
  rw [completion_assoc]
  dsimp +instances [pairs, raw, edge]
  simp only [PointwiseInverse.equivalence_hom]
  dsimp +instances [edgeHom, ConstantIndexedCone.rebase, IndexedProductMapping.assembleTrans,
    completion, AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core]
  simp only [AtomicIndexedDiagram.comparison_app, AtomicIndexedDiagram.comparison_naturality]
  dsimp +instances [AtomicIndexedDiagram.restriction, reindex,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  exact congrArg Iso.hom (UnitTripleStructure.targetPad_formula _ _ _)

end IndexedCompletionUnit

namespace IndexedCompletionUnit
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open FiniteHigherCell IndexedMapTriple IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (F : Diagram (Finset α))
  {V W U X : Finset α} (h : V < W) (k : W < U) (l : U < X)

theorem leftExpansion_component (x : F.fiber X) (p : V) :
    (leftExpansion (pairs F) h k l x).hom p =
      (UnitTripleStructure.leftStart (unitQuad F h k l p) x).hom := by
  dsimp +instances [leftExpansion, obj, AtomicCover.atomicRestriction,
    completion, AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  simp only [chi_component, pointPair_component]
  dsimp +instances [pairs, raw, edge]
  simp only [PointwiseInverse.equivalence_hom]
  dsimp +instances [edgeHom, ConstantIndexedCone.rebase, IndexedProductMapping.assembleTrans,
    completion, AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core]
  simp only [AtomicIndexedDiagram.comparison_app]
  dsimp +instances [AtomicIndexedDiagram.restriction, reindex,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  rfl

theorem triple_left_component (x : F.fiber X) (p : V) :
    (leftExpansion (pairs F) h k l x ≪≫ targetComparison (pairs F) h k l x).hom p =
      (PentagonRotation.left (unitQuad F h k l p) x).hom := by
  change (leftExpansion (pairs F) h k l x).hom p ≫ (targetComparison (pairs F) h k l x).hom p = _
  rw [leftExpansion_component, target_component]
  exact congrArg Iso.hom (UnitTripleStructure.left_eq (unitQuad F h k l p) x)

end IndexedCompletionUnit

namespace UnitTripleRightStructure
open CategoryTheory Bicategory SquareKit
variable (d : IndexedPentagon.Quad) (t : d.E)
set_option quotPrecheck false
local notation "a" => d.c012.app (d.r23.obj (d.r34.obj t))
local notation "b" => d.c023.app (d.r34.obj t)
local notation "c" => d.c034.app t
local notation "f" => d.r01.map (d.r12.map (d.c234.app t))
local notation "g" => d.r01.map (d.c124.app t)
local notation "e" => d.c014.app t

def source := (f ≫ g) ≫ e

def sourceComparison : PentagonRotation.start d t ≅ source d t :=
  whiskerRightIso (d.mappedMiddle t) e

def expansion : source d t ≅ PentagonRotation.finish d t :=
  (α_ f g e) ≪≫ whiskerLeftIso f
    ((d.a0124 t).symm ≪≫ whiskerLeftIso (d.c012.app (d.r24.obj t)) (ρ_ (d.c024.app t)).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (d.c012.naturality (d.c234.app t)) (d.c024.app t ≫ 𝟙 _) ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso a (
      (α_ _ _ _).symm ≪≫ whiskerRightIso
        ((d.a0234 t).symm ≪≫ whiskerLeftIso b (ρ_ c).symm) (𝟙 _) ≪≫
      (α_ _ _ _) ≪≫ whiskerLeftIso b (α_ _ _ _))

def right := sourceComparison d t ≪≫ expansion d t

theorem right_eq : right d t = PentagonRotation.right d t := by
  apply Iso.ext
  dsimp +instances [right, sourceComparison, expansion, PentagonRotation.right,
    PentagonRotation.suffix, PentagonRotation.unitPad,
    IndexedPentagon.Quad.edge23, IndexedPentagon.Quad.edge04,
    IndexedPentagon.Quad.edge43]
  bicategory

end UnitTripleRightStructure

namespace IndexedCompletionUnit
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open FiniteHigherCell IndexedMapTriple IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} (F : Diagram (Finset α))
  {V W U X : Finset α} (h : V < W) (k : W < U) (l : U < X)

theorem sourceComparison_component (x : F.fiber X) (p : V) :
    (sourceComparison (pairs F) h k l x).hom p =
      (UnitTripleRightStructure.sourceComparison (unitQuad F h k l p) x).hom := rfl

theorem mappedPair_component (x : F.fiber X) (p : V) :
    (mappedPair (pairs F) h k l x).hom p =
      (chi (pairs F) k l x).hom ⟨p.val, h.le p.property⟩ := by
  dsimp +instances [mappedPair, mapSquare, pairs, raw, completion,
    AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core,
    AtomicIndexedDiagram.restriction, reindex,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  simp only [whiskerLeft_id, Category.id_comp, Category.comp_id]

theorem rightExpansion_component (x : F.fiber X) (p : V) :
    (rightExpansion (pairs F) h k l x).hom p =
      (UnitTripleRightStructure.expansion (unitQuad F h k l p) x).hom := by
  dsimp +instances [rightExpansion, obj, AtomicCover.atomicRestriction,
    completion, AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  dsimp +instances [AtomicIndexedDiagram.restriction, reindex,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  simp only [mappedPair_component, chi_component, pointPair_component]
  dsimp +instances [pairs, raw, edge]
  simp only [PointwiseInverse.equivalence_hom]
  dsimp +instances [edgeHom, ConstantIndexedCone.rebase, IndexedProductMapping.assembleTrans,
    completion, AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core]
  simp only [AtomicIndexedDiagram.comparison_app]
  dsimp +instances [AtomicIndexedDiagram.restriction, reindex,
    IndexedProduct.bicategory, IndexedProduct.categoryStruct]
  rfl

theorem triple_right_component (x : F.fiber X) (p : V) :
    (sourceComparison (pairs F) h k l x ≪≫ rightExpansion (pairs F) h k l x).hom p =
      (PentagonRotation.right (unitQuad F h k l p) x).hom := by
  change (sourceComparison (pairs F) h k l x).hom p ≫ (rightExpansion (pairs F) h k l x).hom p = _
  rw [sourceComparison_component, rightExpansion_component]
  exact congrArg Iso.hom (UnitTripleRightStructure.right_eq (unitQuad F h k l p) x)

theorem triple (x : F.fiber X) : Compatible (pairs F) h k l x := by
  apply Iso.ext
  funext p
  rw [triple_left_component, triple_right_component]
  exact congrArg Iso.hom (PentagonRotation.coherent (unitQuad F h k l p) x (unitQuad_coherent F h k l p))

/-- The actual restriction map to the singleton product. The coherence of its
pair modifications uses the input pentagon with a normalized bottom edge. -/
def unit : IndexedMapTriple.Map F (completion F) where
  toPairData := pairs F
  triple := triple F

end IndexedCompletionUnit

end SquareKit.FiniteOverlap
