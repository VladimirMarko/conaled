import SquareKit.FiniteOverlap.UnitEdges

/-! Transport of pair modifications and the completion unit on pairs. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace GlobalPair
open CategoryTheory Bicategory SquareKit ConstantIndexedCone
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
def transportLeft {F G H : Pseudofunctor A B} (e : F = G)
    (p : F.toPrelaxFunctor = G.toPrelaxFunctor) (a : G ⟶ H) :
    eqToHom e ≫ a ≅ rebase a e.symm rfl p.symm rfl := by
  cases F; cases G; cases H; cases p
  refine Pseudofunctor.StrongTrans.isoMk
    (fun x => eqToIso ?_ ≪≫ λ_ (a.app x)) ?_
  · simp only [Pseudofunctor.StrongTrans.comp_app, FiniteHigherCell.eqToHom_app]
    rfl
  · cases e
    intro x y f
    dsimp [rebase]
    simp

def transportRight {F G H : Pseudofunctor A B} (a : F ⟶ G) (e : G = H)
    (p : G.toPrelaxFunctor = H.toPrelaxFunctor) :
    a ≫ eqToHom e ≅ rebase a rfl e rfl p := by
  cases F; cases G; cases H; cases p
  refine Pseudofunctor.StrongTrans.isoMk
    (fun x => eqToIso ?_ ≪≫ ρ_ (a.app x)) ?_
  · simp only [Pseudofunctor.StrongTrans.comp_app, FiniteHigherCell.eqToHom_app]
    rfl
  · cases e
    intro x y f
    dsimp [rebase]
    simp

theorem rebase_rebase {F G F' G' F'' G'' : Pseudofunctor A B}
    (a : F ⟶ G) (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    (eF' : F' = F'') (eG' : G' = G'')
    (pF' : F'.toPrelaxFunctor = F''.toPrelaxFunctor)
    (pG' : G'.toPrelaxFunctor = G''.toPrelaxFunctor) :
    rebase (rebase a eF eG pF pG) eF' eG' pF' pG' =
      rebase a (eF.trans eF') (eG.trans eG') (pF.trans pF') (pG.trans pG') := by
  cases eF; cases eG; cases eF'; cases eG'; cases F; cases G
  rfl

def transportSandwich {F G F' G' : Pseudofunctor A B} (a : F ⟶ G)
    (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor) :
    eqToHom eF.symm ≫ a ≫ eqToHom eG ≅ rebase a eF eG pF pG :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (transportLeft eF.symm pF.symm a) _ ≪≫
    transportRight _ eG pG ≪≫ eqToIso (rebase_rebase a eF rfl pF rfl rfl eG rfl pG)

def sixTransport {F G F' G' H H' J : Pseudofunctor A B}
    (a : F ⟶ G) (b : G' ⟶ H) (c : H' ⟶ J)
    (eF : F = F') (eG : G = G') (eH : H = H')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    (pH : H.toPrelaxFunctor = H'.toPrelaxFunctor) :
    eqToHom eF.symm ≫ a ≫ eqToHom eG ≫ b ≫ eqToHom eH ≫ c ≅
      rebase a eF eG pF pG ≫ rebase b rfl eH rfl pH ≫ c :=
  whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (transportSandwich a eF eG pF pG) _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (transportRight b eH pH) c)

end GlobalPair
namespace GlobalPairClean
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open FiniteHigherMap GlobalPair ConstantIndexedCone
variable {I : Type} [PartialOrder I] {F S : IndexedDiagram.Core I}
  (H : RawMap F S) {i j k : I} (hij : i < j) (hjk : j < k)

def first := rebase (preTrans (F.restriction hjk) (H.edge hij).hom)
  (comp_assoc (F.restriction hjk) (F.restriction hij) (H.obj i)).symm
  (comp_assoc (F.restriction hjk) (H.obj j) (S.restriction hij)).symm rfl rfl

def second := rebase (postTrans (S.restriction hij) (H.edge hjk).hom) rfl
  (comp_assoc (H.obj k) (S.restriction hjk) (S.restriction hij)) rfl rfl

def third := preTrans (H.obj k) (S.comparison hij hjk).hom

def pasted := first H hij hjk ≫ second H hij hjk ≫ third H hij hjk

def pastedNormalization : leftPasted (H.triangle hij hjk) ≅ pasted H hij hjk :=
  sixTransport (preTrans (F.restriction hjk) (H.edge hij).hom)
    (postTrans (S.restriction hij) (H.edge hjk).hom)
    (preTrans (H.obj k) (S.comparison hij hjk).hom)
    (comp_assoc (F.restriction hjk) (F.restriction hij) (H.obj i)).symm
    (comp_assoc (F.restriction hjk) (H.obj j) (S.restriction hij)).symm
    (comp_assoc (H.obj k) (S.restriction hjk) (S.restriction hij)) rfl rfl rfl

end GlobalPairClean

namespace IndexedCompletionUnit
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open ClosedRestriction IndexedProduct IndexedProductMapping
open scoped Pseudofunctor.StrongTrans
variable {α : Type} [DecidableEq α] (F : Diagram (Finset α))
  {V W U : Finset α} (h : V < W) (k : W < U)

def pointPair (p : V) :=
  (TripleNaturality.normalized _ _ _ _ _ _ _ _ _ _
    (NormalizedAssociator.associativity F (Finset.singleton_subset_iff.mpr p.property) h k)).symm

def middle := ConstantIndexedCone.rebase
  (GlobalPairClean.first (raw F) h k ≫ GlobalPairClean.second (raw F) h k)
  rfl (congrArg (fun R => (obj F U).comp R)
    (AtomicIndexedDiagram.restriction_comp (fun p => F.fiber {p}) h k)) rfl rfl

def firstPair : FiniteHigherMap.leftDirect ((raw F).triangle h k) ≅ middle F h k :=
  Pseudofunctor.StrongTrans.isoMk
    (fun x => Pi.isoMk (fun p : V => FiniteHigherCell.appIso (pointPair F h k p) x)) (by
      intro x y f
      funext p
      have n := (pointPair F h k p).hom.as.naturality f
      dsimp +instances [middle, GlobalPairClean.first, GlobalPairClean.second,
        ConstantIndexedCone.rebase, FiniteHigherMap.leftDirect,
        IndexedMap.RawMap.triangle, IndexedMap.triangleDiagram,
        raw, edge, edgeHom, PseudofunctorMapping.preTrans,
        PseudofunctorPostcomposition.postTrans, assembleTrans,
        TripleComponent.right, TripleNaturality.normalizedLeft,
        FiniteHigherCell.appIso] at n ⊢
      simp only [PointwiseInverse.equivalence_hom]
      dsimp +instances [obj, AtomicCover.atomicRestriction, completion,
        AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core,
        AtomicIndexedDiagram.restriction, reindex, assemble,
        IndexedProduct.bicategory, IndexedProduct.categoryStruct,
        pointComparison]
      simpa only [Category.id_comp, Category.comp_id] using n)

def secondPair : middle F h k ≅ GlobalPairClean.pasted (raw F) h k :=
  Pseudofunctor.StrongTrans.isoMk
    (fun x => Pi.isoMk (fun p : V => whiskerLeftIso
      ((pointComparison F h p).hom.app ((F.restriction k).obj x))
      (ρ_ ((pointComparison F k ⟨p.val, h.le p.property⟩).hom.app x)).symm)) (by
      intro x y f
      dsimp +instances [middle, GlobalPairClean.pasted, GlobalPairClean.first,
        GlobalPairClean.second, GlobalPairClean.third, ConstantIndexedCone.rebase,
        raw, edge, edgeHom, PseudofunctorMapping.preTrans,
        PseudofunctorPostcomposition.postTrans, assembleTrans]
      simp only [PointwiseInverse.equivalence_hom]
      funext p
      dsimp +instances [completion, AtomicIndexedDiagram.diagram,
        AtomicIndexedDiagram.core]
      simp only [AtomicIndexedDiagram.comparison_app,
        AtomicIndexedDiagram.comparison_naturality]
      dsimp +instances [AtomicIndexedDiagram.restriction, reindex,
        IndexedProduct.bicategory, IndexedProduct.categoryStruct]
      simp only [Category.id_comp, Category.comp_id]
      bicategory)

def pair : FiniteHigherMap.leftDirect ((raw F).triangle h k) ≅
    FiniteHigherMap.leftPasted ((raw F).triangle h k) :=
  firstPair F h k ≪≫ secondPair F h k ≪≫ (GlobalPairClean.pastedNormalization (raw F) h k).symm

def pairs : IndexedMap.PairData F.toCore (completion F).toCore where
  toRawMap := raw F
  pair := pair F

end IndexedCompletionUnit

namespace GlobalPairResolvedTransport
open CategoryTheory Bicategory SquareKit ConstantIndexedCone GlobalPair FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

theorem sixTransport_app {F G F' G' H H' J : Pseudofunctor A B}
    (a : F ⟶ G) (b : G' ⟶ H) (c : H' ⟶ J)
    (eF : F = F') (eG : G = G') (eH : H = H')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    (pH : H.toPrelaxFunctor = H'.toPrelaxFunctor) (x : A) :
    HEq (appIso (sixTransport a b c eF eG eH pF pG pH) x)
      ((λ_ (a.app x ≫ 𝟙 (G.obj x) ≫ (rebase b eG.symm rfl pG.symm rfl).app x ≫
          𝟙 (H.obj x) ≫ (rebase c eH.symm rfl pH.symm rfl).app x)) ≪≫
        whiskerLeftIso (a.app x)
          ((λ_ ((rebase b eG.symm rfl pG.symm rfl).app x ≫ 𝟙 (H.obj x) ≫
              (rebase c eH.symm rfl pH.symm rfl).app x)) ≪≫
            whiskerLeftIso ((rebase b eG.symm rfl pG.symm rfl).app x)
              (λ_ ((rebase c eH.symm rfl pH.symm rfl).app x)))) := by
  cases eF; cases eG; cases eH
  cases F; cases G; cases H; cases J
  apply heq_of_eq
  apply Iso.ext
  dsimp +instances [sixTransport, transportSandwich, transportLeft, transportRight,
    appIso, rebase, Pseudofunctor.StrongTrans.isoMk]
  bicategory
end GlobalPairResolvedTransport

namespace GlobalPairResolvedClean
open CategoryTheory Bicategory SquareKit ConstantIndexedCone GlobalPair GlobalPairResolvedTransport
open IndexedDiagram IndexedMap IndexedMapTriple FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S : IndexedDiagram.Core I}
  (H : PairData F S) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k)
set_option quotPrecheck false
local notation "a" => (H.edge hij).hom.app ((F.restriction hjk).obj x)
local notation "b" => (S.restriction hij).map ((H.edge hjk).hom.app x)
local notation "c" => (S.comparison hij hjk).hom.app ((H.obj k).obj x)

def canonical := (λ_ (a ≫ 𝟙 _ ≫ b ≫ 𝟙 _ ≫ c)) ≪≫
  whiskerLeftIso a ((λ_ (b ≫ 𝟙 _ ≫ c)) ≪≫ whiskerLeftIso b (λ_ c))

theorem clean_heq : HEq
    (appIso (GlobalPairClean.pastedNormalization H.toRawMap hij hjk) x)
    (canonical H hij hjk x) := by
  exact sixTransport_app (preTrans (F.restriction hjk) (H.edge hij).hom)
    (postTrans (S.restriction hij) (H.edge hjk).hom)
    (preTrans (H.obj k) (S.comparison hij hjk).hom)
    (comp_assoc (F.restriction hjk) (F.restriction hij) (H.obj i)).symm
    (comp_assoc (F.restriction hjk) (H.obj j) (S.restriction hij)).symm
    (comp_assoc (H.obj k) (S.restriction hjk) (S.restriction hij)) rfl rfl rfl x

theorem pastedApp_heq : HEq (leftPastedAppIso (triangleMap H hij hjk) x)
    (canonical H hij hjk x) := by
  unfold leftPastedAppIso
  exact cast_heq _ _

theorem clean_component : appIso (GlobalPairClean.pastedNormalization H.toRawMap hij hjk) x =
    leftPastedAppIso (triangleMap H hij hjk) x :=
  eq_of_heq ((clean_heq H hij hjk x).trans (pastedApp_heq H hij hjk x).symm)
end GlobalPairResolvedClean

namespace IndexedCompletionUnit
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open FiniteHigherCell IndexedMapTriple
open scoped Pseudofunctor.StrongTrans
theorem appIso_cancel {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
    {P Q : Pseudofunctor A B} {a b c d : P ⟶ Q}
    (f : a ≅ b) (g : b ≅ c) (h : d ≅ c) (x : A) :
    appIso (f ≪≫ g ≪≫ h.symm) x ≪≫ appIso h x = appIso (f ≪≫ g) x := by
  apply Iso.ext
  change (f.hom.as.app x ≫ g.hom.as.app x ≫ h.inv.as.app x) ≫ h.hom.as.app x = _
  have cancel := congrArg (fun m => m.as.app x) h.inv_hom_id
  change h.inv.as.app x ≫ h.hom.as.app x = 𝟙 _ at cancel
  simp only [Category.assoc, cancel, Category.comp_id]
  rfl

variable {α : Type} (F : Diagram (Finset α))
  {V W U : Finset α} (h : V < W) (k : W < U)

theorem chi_normalized (x : F.fiber U) :
    chi (pairs F) h k x = appIso (firstPair F h k ≪≫ secondPair F h k) x := by
  have e := GlobalPairResolvedClean.clean_component (pairs F) h k x
  change appIso (pair F h k) x ≪≫ leftPastedAppIso (triangleMap (pairs F) h k) x = _
  rw [← e]
  exact appIso_cancel (firstPair F h k) (secondPair F h k)
    (GlobalPairClean.pastedNormalization (raw F) h k) x

theorem chi_component (x : F.fiber U) (p : V) :
    (chi (pairs F) h k x).hom p =
      (appIso (pointPair F h k p) x ≪≫
        whiskerLeftIso ((pointComparison F h p).hom.app ((F.restriction k).obj x))
          (ρ_ ((pointComparison F k ⟨p.val, h.le p.property⟩).hom.app x)).symm).hom := by
  rw [chi_normalized]
  rfl

end IndexedCompletionUnit

end SquareKit.FiniteOverlap
