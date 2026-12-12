import SquareKit.FiniteOverlap.PairComposition

/-! Lifting pair data by locally equivalent postcomposition. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace PairCancellation
open CategoryTheory Bicategory SquareKit GlobalPair
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  {F G F' G' : Pseudofunctor A B}
  (eF : F = F') (eG : G = G')
  (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
  (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)

def undo {a b : F ⟶ G} (m : rebase a eF eG pF pG ≅ rebase b eF eG pF pG) : a ≅ b := by
  cases eF; cases eG; cases F; cases G
  exact m

theorem redo {a b : F ⟶ G} (m : rebase a eF eG pF pG ≅ rebase b eF eG pF pG) :
    rebaseIso eF eG pF pG (undo eF eG pF pG m) = m := by
  cases eF; cases eG; cases F; cases G
  apply Iso.ext
  ext x
  rfl

def moveEquivalence (e : Bicategory.Equivalence F G) :
    Bicategory.Equivalence F' G' := by
  cases eF; cases eG
  exact e

theorem move_hom (e : Bicategory.Equivalence F G) :
    (moveEquivalence eF eG pF pG e).hom = rebase e.hom eF eG pF pG := by
  cases eF; cases eG; cases F; cases G
  rfl

end PairCancellation

namespace PairCancellation
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairTriangle GlobalPairAssembly
open IndexedMap IndexedMapComposition FiniteHigherMap
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : RawMap F S) (K : PairData S T) {i j k : I} (h : i < j) (q : j < k)

def remaining : Bicategory.Equivalence ((H.obj k).comp ((S.restriction (lt_trans h q)).comp (K.obj i)))
    (((H.obj k).comp (K.obj k)).comp (T.restriction (lt_trans h q))) :=
  moveEquivalence rfl (comp_assoc _ _ _).symm rfl rfl
    (Biequivalence.mapEquivalence (pre (H.obj k)) (K.edge (lt_trans h q)))

theorem remaining_hom : (remaining H K h q).hom = remainder H K h q := by
  unfold remaining
  rw [move_hom]
  rfl

def finalFace : middleRoute H K h q ≅ leftPasted ((rawCompose H K.toRawMap).triangle h q) :=
  middleFace H K h q ≪≫ exchangeFace H K h q ≪≫ (targetExpanded H K h q).symm ≪≫
    (targetFace H K h q).symm

variable (m : leftDirect ((rawCompose H K.toRawMap).triangle h q) ≅
    leftPasted ((rawCompose H K.toRawMap).triangle h q))

def middleIso : directRoute H K h q ≅ middleRoute H K h q :=
  (directFace H K h q).symm ≪≫ m ≪≫ (finalFace H K h q).symm

def cancelRight {C : Type*} [Bicategory C] {a b c : C} (e : Bicategory.Equivalence b c)
    {t : b ⟶ c} (ht : e.hom = t) {f g : a ⟶ b} (n : f ≫ t ≅ g ≫ t) : f ≅ g := by
  subst t
  exact (HomWhiskering.right a e.hom).preimageIso n

theorem cancelRight_spec {C : Type*} [Bicategory C] {a b c : C} (e : Bicategory.Equivalence b c)
    {t : b ⟶ c} (ht : e.hom = t) {f g : a ⟶ b} (n : f ≫ t ≅ g ≫ t) :
    whiskerRightIso (cancelRight e ht n) t = n := by
  subst t
  apply Iso.ext
  exact (HomWhiskering.right a e.hom).map_preimage n.hom

def image :
    postTrans (K.obj i) (leftDirect (H.triangle h q)) ≅
    postTrans (K.obj i) (leftPasted (H.triangle h q)) := by
  have n := middleIso H K h q m
  unfold directRoute middleRoute at n
  exact undo (comp_assoc ((F.restriction q).comp (F.restriction h)) (H.obj i) (K.obj i))
    (comp_assoc (H.obj k) (S.restriction (lt_trans h q)) (K.obj i)) rfl rfl (cancelRight (remaining H K h q) (remaining_hom H K h q) n)

variable [∀ a b, ((K.obj i).toPrelaxFunctor.mapFunctor a b).IsEquivalence]

def reflectPair : leftDirect (H.triangle h q) ≅ leftPasted (H.triangle h q) :=
  (postHom (K.obj i) _ _).preimageIso (image H K h q m)

end PairCancellation

namespace PairCancellation
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairTriangle GlobalPairAssembly
open IndexedMap IndexedMapComposition FiniteHigherMap
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : RawMap F S) (K : PairData S T) {i j k : I} (h : i < j) (q : j < k)

def push (n : leftDirect (H.triangle h q) ≅ leftPasted (H.triangle h q)) :
    directRoute H K h q ≅ middleRoute H K h q :=
  whiskerRightIso (rebaseIso (comp_assoc ((F.restriction q).comp (F.restriction h)) (H.obj i) (K.obj i))
    (comp_assoc (H.obj k) (S.restriction (lt_trans h q)) (K.obj i)) rfl rfl
    ((post (K.obj i)).map₂Iso n)) (remainder H K h q)

theorem map_preimage {C D : Type*} [Category C] [Category D] (L : C ⥤ D)
    [L.Full] [L.Faithful] {a b : C} (n : L.obj a ≅ L.obj b) :
    L.mapIso (L.preimageIso n) = n := by
  apply Iso.ext
  exact L.map_preimage n.hom

variable (m : leftDirect ((rawCompose H K.toRawMap).triangle h q) ≅
    leftPasted ((rawCompose H K.toRawMap).triangle h q))
  [∀ a b, ((K.obj i).toPrelaxFunctor.mapFunctor a b).IsEquivalence]

theorem pushed : push H K h q (reflectPair H K h q m) = middleIso H K h q m := by
  have e : (post (K.obj i)).map₂Iso (reflectPair H K h q m) = image H K h q m :=
    map_preimage (postHom (K.obj i) _ _) (image H K h q m)
  unfold push
  erw [e]
  unfold image
  rw [redo]
  exact cancelRight_spec _ (remaining_hom H K h q) (middleIso H K h q m)

end PairCancellation

namespace PairCancellation
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairTriangle GlobalPairAssembly
open IndexedMap IndexedMapComposition FiniteHigherMap
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : RawMap F S) (K : PairData S T) {i j k : I} (h : i < j) (q : j < k)

variable (M : PairData F S)
theorem first_factor : firstFace M K h q =
    directFace M.toRawMap K h q ≪≫ push M.toRawMap K h q (M.pair h q) := by
  unfold firstFace directFace push
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight, Category.assoc]

theorem global_factor : globalPair M K h q =
    directFace M.toRawMap K h q ≪≫ push M.toRawMap K h q (M.pair h q) ≪≫
    finalFace M.toRawMap K h q := by
  rw [globalPair, first_factor]
  simp only [finalFace, Iso.trans_assoc]

variable (m : ∀ {i j k : I} (h : i < j) (q : j < k),
    leftDirect ((rawCompose H K.toRawMap).triangle h q) ≅
    leftPasted ((rawCompose H K.toRawMap).triangle h q))
  [∀ i a b, ((K.obj i).toPrelaxFunctor.mapFunctor a b).IsEquivalence]

def lift : PairData F S where
  toRawMap := H
  pair h q := reflectPair H K h q (m h q)

theorem recover : globalPair (lift H K m) K h q = m h q := by
  rw [global_factor]
  change directFace H K h q ≪≫ push H K h q (reflectPair H K h q (m h q)) ≪≫ finalFace H K h q = _
  rw [pushed]
  simp [middleIso, Iso.trans_assoc]

end PairCancellation

end SquareKit.FiniteOverlap
