import SquareKit.FiniteOverlap.InverseEdges

/-! Natural pair data determined by counit squares. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace CounitBoundary
open CategoryTheory Bicategory SquareKit GlobalPair
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  {P : Pseudofunctor A A} {Q : Pseudofunctor B B}
  (a : Pseudofunctor A B) (b : Pseudofunctor A B)
  (c : a ⟶ b) (δ : P ⟶ Pseudofunctor.id A) (ε : Q ⟶ Pseudofunctor.id B)

def lower := rebase (preTrans a ε) rfl (comp_id a) rfl rfl
def upper := rebase (postTrans a δ) rfl (id_comp a) rfl rfl

def direct : postTrans Q c ≫ lower b ε ≅ lower a ε ≫ c :=
  rebaseIso rfl (comp_id b) rfl rfl (Interchanger.exchange c ε) ≪≫
    Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
      intro x y f
      dsimp +instances [rebase, ConstantIndexedCone.rebase, lower, preTrans, postTrans]
      simp [Pseudofunctor.id])

def pasted : preTrans P c ≫ upper b δ ≅ upper a δ ≫ c :=
  Pseudofunctor.StrongTrans.isoMk (fun x => (c.naturality (δ.app x)).symm) (by
    intro x y f
    have n := (Interchanger.exchange δ c).inv.as.naturality f
    dsimp +instances [Interchanger.exchange, rebase, ConstantIndexedCone.rebase,
      upper, preTrans, postTrans, Pseudofunctor.id] at n ⊢
    simpa using n)
end CounitBoundary

namespace CounitPair
open CategoryTheory Bicategory SquareKit GlobalPair CounitBoundary
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open IndexedMap GlobalPairClean FiniteHigherMap
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F : IndexedDiagram.Core I}
  (H : RawMap F F) (ε : ∀ i, Bicategory.Equivalence (H.obj i) (Pseudofunctor.id _))
  (s : ∀ {i j : I} (h : i < j), (H.edge h).hom ≫ upper (F.restriction h) (ε j).hom ≅
    lower (F.restriction h) (ε i).hom)
  {i j k : I} (h : i < j) (q : j < k)

def bridge := rebase (preTrans (F.restriction q) (upper (F.restriction h) (ε j).hom))
  (comp_assoc (F.restriction q) (H.obj j) (F.restriction h)).symm rfl rfl rfl

def firstSquare : first H h q ≫ bridge H ε h q ≅
    lower ((F.restriction q).comp (F.restriction h)) (ε i).hom :=
  rebaseIso (comp_assoc (F.restriction q) (F.restriction h) (H.obj i)).symm rfl rfl rfl
    ((pre (F.restriction q)).map₂Iso (s h))

def secondSquare : second H h q ≫ upper ((F.restriction q).comp (F.restriction h)) (ε k).hom ≅
    bridge H ε h q := by
  let n := postComp (F.restriction h) (H.edge q).hom (upper (F.restriction q) (ε k).hom)
  refine ?_ ≪≫ n.symm ≪≫ (post (F.restriction h)).map₂Iso (s q) ≪≫ ?_
  · refine Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) ?_
    intro x y f
    dsimp +instances [second, upper, rebase, ConstantIndexedCone.rebase, postTrans, Pseudofunctor.comp]
    simp [Category.assoc]
  · refine Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) ?_
    intro x y f
    dsimp +instances [bridge, lower, upper, rebase, ConstantIndexedCone.rebase, postTrans, preTrans]
    simp
    rfl

end CounitPair

namespace CounitPair
open CategoryTheory Bicategory SquareKit GlobalPair CounitBoundary
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open IndexedMap GlobalPairClean FiniteHigherMap
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F : IndexedDiagram.Core I}
  (H : RawMap F F) (ε : ∀ i, Bicategory.Equivalence (H.obj i) (Pseudofunctor.id _))
  (s : ∀ {i j : I} (h : i < j), (H.edge h).hom ≫ upper (F.restriction h) (ε j).hom ≅
    lower (F.restriction h) (ε i).hom)
  {i j k : I} (h : i < j) (q : j < k)

def common := lower ((F.restriction q).comp (F.restriction h)) (ε i).hom ≫ (F.comparison h q).hom
def tail := upper (F.restriction (lt_trans h q)) (ε k).hom

def directRoute : leftDirect (H.triangle h q) ≫ tail H ε h q ≅ common H ε h q :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (s (lt_trans h q)) ≪≫
    CounitBoundary.direct _ _ (F.comparison h q).hom (ε i).hom

def pastedRoute : GlobalPairClean.pasted H h q ≫ tail H ε h q ≅ common H ε h q :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ ((α_ _ _ _) ≪≫
    whiskerLeftIso _ (CounitBoundary.pasted _ _ (F.comparison h q).hom (ε k).hom) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (secondSquare H ε s h q) _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (firstSquare H ε s h q) _

def tailEquivalence := PairCancellation.moveEquivalence rfl
    (id_comp (F.restriction (lt_trans h q))) rfl rfl
    (Biequivalence.mapEquivalence (post (F.restriction (lt_trans h q))) (ε k))

theorem tail_hom : (tailEquivalence H ε h q).hom = tail H ε h q := by
  unfold tailEquivalence
  rw [PairCancellation.move_hom]
  rfl

def canonicalPair : leftDirect (H.triangle h q) ≅ leftPasted (H.triangle h q) :=
  PairCancellation.cancelRight _ (tail_hom H ε h q)
    (directRoute H ε s h q ≪≫ (pastedRoute H ε s h q).symm) ≪≫
  (pastedNormalization H h q).symm

end CounitPair

end SquareKit.FiniteOverlap
