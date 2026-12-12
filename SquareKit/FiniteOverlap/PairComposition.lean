import SquareKit.FiniteOverlap.PairTransport

/-! Composition of weak maps on natural pair data. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedMapComposition
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap FiniteHigherCell
open FiniteHigherMapComposition FiniteHigherCompletion Biequivalence
open PseudofunctorMapping PseudofunctorPostcomposition
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}

def rawCompose (H : RawMap F S) (K : RawMap S T) : RawMap F T where
  obj i := (H.obj i).comp (K.obj i)
  edge {i j} hij := composeComparison (F.restriction hij) (S.restriction hij) (T.restriction hij)
    (H.obj j) (H.obj i) (K.obj j) (K.obj i) (H.edge hij) (K.edge hij)

theorem equalityEquivalence_hom {B : Type*} [Bicategory B] {a b : B} (h : a = b) :
    (equalityEquivalence h).hom = eqToHom h := by
  cases h
  rfl

def composeApp (H : RawMap F S) (K : RawMap S T) {i j : I} (hij : i < j) (x : F.fiber j) :
    ((rawCompose H K).edge hij).hom.app x ≅
      (K.obj i).map ((H.edge hij).hom.app x) ≫ (K.edge hij).hom.app ((H.obj j).obj x) := by
  dsimp only [rawCompose, composeComparison, equivalenceComp,
    Bicategory.Equivalence.mkOfAdjointifyCounit, mapEquivalence]
  simp only [equalityEquivalence_hom, Pseudofunctor.StrongTrans.comp_app, FiniteHigherCell.eqToHom_app]
  exact (λ_ _) ≪≫ whiskerLeftIso _ ((λ_ _) ≪≫ (ρ_ _))
end IndexedMapComposition

namespace GlobalPair
open CategoryTheory Bicategory SquareKit
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

/-- Change both endpoint presentations without changing maps or naturality data. -/
abbrev rebase {F G F' G' : Pseudofunctor A B} (a : F ⟶ G)
    (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor) : F' ⟶ G' :=
  ConstantIndexedCone.rebase a eF eG pF pG

def rebaseIso {F G F' G' : Pseudofunctor A B}
    (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    {a b : F ⟶ G} (m : a ≅ b) :
    rebase a eF eG pF pG ≅ rebase b eF eG pF pG := by
  cases F; cases G; cases F'; cases G'; cases pF; cases pG
  exact Pseudofunctor.StrongTrans.isoMk
    (fun x => (PseudofunctorCoherence.evaluation _ _ x).mapIso m)
    (fun f => m.hom.as.naturality f)

variable {C D : Type} [Bicategory.{0,0} C] [Bicategory.{0,0} D]

def prePre (R : Pseudofunctor A B) (S : Pseudofunctor B C)
    {P Q : Pseudofunctor C D} (a : P ⟶ Q) :
    rebase (preTrans R (preTrans S a))
      (comp_assoc R S P).symm (comp_assoc R S Q).symm rfl rfl ≅
      preTrans (R.comp S) a :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _)
    (by intro x y f; dsimp [rebase, ConstantIndexedCone.rebase, preTrans]; simp)

def prePost (R : Pseudofunctor A B) (S : Pseudofunctor C D)
    {P Q : Pseudofunctor B C} (a : P ⟶ Q) :
    rebase (preTrans R (postTrans S a))
      (comp_assoc R P S).symm (comp_assoc R Q S).symm rfl rfl ≅
      postTrans S (preTrans R a) :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _)
    (by intro x y f; dsimp [rebase, ConstantIndexedCone.rebase, preTrans, postTrans]; simp)

def postPost (R : Pseudofunctor B C) (S : Pseudofunctor C D)
    {P Q : Pseudofunctor A B} (a : P ⟶ Q) :
    rebase (postTrans S (postTrans R a))
      (comp_assoc P R S) (comp_assoc Q R S) rfl rfl ≅
      postTrans (R.comp S) a :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _)
    (by intro x y f; dsimp [rebase, ConstantIndexedCone.rebase, preTrans, postTrans, Pseudofunctor.comp]
        simp [S.map₂_iso_inv, Category.assoc])

theorem rebase_comp {F G H F' G' H' : Pseudofunctor A B}
    (a : F ⟶ G) (b : G ⟶ H) (eF : F = F') (eG : G = G') (eH : H = H')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    (pH : H.toPrelaxFunctor = H'.toPrelaxFunctor) :
    rebase (a ≫ b) eF eH pF pH =
      rebase a eF eG pF pG ≫ rebase b eG eH pG pH := by
  cases eF; cases eG; cases eH; cases F; cases G; cases H
  rfl

def fiveTransport {F G F' G' H H' : Pseudofunctor A B}
    (a : F ⟶ G) (b : G' ⟶ H)
    (eF : F = F') (eG : G = G') (eH : H = H')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    (pH : H.toPrelaxFunctor = H'.toPrelaxFunctor) :
    eqToHom eF.symm ≫ a ≫ eqToHom eG ≫ b ≫ eqToHom eH ≅
      rebase a eF eG pF pG ≫ rebase b rfl eH rfl pH :=
  whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (transportSandwich a eF eG pF pG) _ ≪≫
    whiskerLeftIso _ (transportRight b eH pH)

end GlobalPair

namespace GlobalPair
open CategoryTheory Bicategory SquareKit
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open FiniteHigherMapComposition Biequivalence FiniteHigherCompletion
open scoped Pseudofunctor.StrongTrans
variable {A B C D E G : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  [Bicategory.{0,0} C] [Bicategory.{0,0} D] [Bicategory.{0,0} E] [Bicategory.{0,0} G]
variable (R : Pseudofunctor A B) (S : Pseudofunctor C D) (U : Pseudofunctor E G)
    (hTop : Pseudofunctor A C) (hBottom : Pseudofunctor B D)
    (kTop : Pseudofunctor C E) (kBottom : Pseudofunctor D G)
    (e : Bicategory.Equivalence (R.comp hBottom) (hTop.comp S))
    (d : Bicategory.Equivalence (S.comp kBottom) (kTop.comp U))

def normalizedEdge : R.comp (hBottom.comp kBottom) ⟶ (hTop.comp kTop).comp U :=
  rebase (postTrans kBottom e.hom) (comp_assoc R hBottom kBottom)
    (comp_assoc hTop S kBottom) rfl rfl ≫
  rebase (preTrans hTop d.hom) rfl (comp_assoc hTop kTop U).symm rfl rfl

theorem composeComparison_hom : (composeComparison R S U hTop hBottom kTop kBottom e d).hom =
    eqToHom (comp_assoc R hBottom kBottom).symm ≫ postTrans kBottom e.hom ≫
      eqToHom (comp_assoc hTop S kBottom) ≫ preTrans hTop d.hom ≫
      eqToHom (comp_assoc hTop kTop U).symm := by
  dsimp only [composeComparison, equivalenceComp,
    Bicategory.Equivalence.mkOfAdjointifyCounit, mapEquivalence]
  simp only [IndexedMapComposition.equalityEquivalence_hom]
  rfl

def edgeNormalization :
    (composeComparison R S U hTop hBottom kTop kBottom e d).hom ≅
      normalizedEdge R S U hTop hBottom kTop kBottom e d :=
  eqToIso (composeComparison_hom R S U hTop hBottom kTop kBottom e d) ≪≫
    fiveTransport (postTrans kBottom e.hom) (preTrans hTop d.hom)
      (comp_assoc R hBottom kBottom) (comp_assoc hTop S kBottom)
      (comp_assoc hTop kTop U).symm rfl rfl rfl

end GlobalPair
namespace GlobalPairTriangle
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap IndexedMapComposition
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open FiniteHigherMap GlobalPair
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : RawMap F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k)

set_option quotPrecheck false
local notation "r" => ((F.restriction hjk).comp (F.restriction hij))
local notation "h0" => (H.obj i)
local notation "k0" => (K.obj i)
local notation "h2" => (H.obj k)
local notation "s02" => (S.restriction (lt_trans hij hjk))
local notation "k2" => (K.obj k)
local notation "t02" => (T.restriction (lt_trans hij hjk))
local notation "fc" => (F.comparison hij hjk).hom
local notation "he" => (H.edge (lt_trans hij hjk)).hom
local notation "ke" => (K.edge (lt_trans hij hjk)).hom

def remainder := rebase (preTrans h2 ke) rfl (comp_assoc h2 k2 t02).symm rfl rfl

def middleRoute : (r).comp ((h0).comp k0) ⟶ ((h2).comp k2).comp t02 :=
  rebase (postTrans k0 (leftPasted (H.triangle hij hjk)))
    (comp_assoc r h0 k0) (comp_assoc h2 s02 k0) rfl rfl ≫ remainder H K hij hjk

def directRoute : (r).comp ((h0).comp k0) ⟶ ((h2).comp k2).comp t02 :=
  rebase (postTrans k0 (leftDirect (H.triangle hij hjk)))
    (comp_assoc r h0 k0) (comp_assoc h2 s02 k0) rfl rfl ≫ remainder H K hij hjk

def directFace : leftDirect ((rawCompose H K.toRawMap).triangle hij hjk) ≅
    directRoute H K hij hjk := by
  let q := rebase (postTrans k0 he)
    (comp_assoc (F.restriction (lt_trans hij hjk)) h0 k0)
    (comp_assoc h2 s02 k0) rfl rfl
  let edge := edgeNormalization (F.restriction (lt_trans hij hjk)) s02 t02
    h2 h0 k2 k0 (H.edge (lt_trans hij hjk)) (K.edge (lt_trans hij hjk))
  let split := rebase_comp (postTrans k0 (postTrans h0 fc)) (postTrans k0 he)
    (comp_assoc r h0 k0)
    (comp_assoc (F.restriction (lt_trans hij hjk)) h0 k0)
    (comp_assoc h2 s02 k0) rfl rfl rfl
  let collect := rebaseIso (comp_assoc r h0 k0) (comp_assoc h2 s02 k0) rfl rfl
    (postComp k0 (postTrans h0 fc) he).symm
  exact whiskerLeftIso _ edge ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightIso (postPost h0 k0 fc).symm q ≪≫
      eqToIso split.symm ≪≫ collect) (remainder H K hij hjk)
end GlobalPairTriangle
namespace GlobalPairTriangle
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap IndexedMapComposition
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open FiniteHigherMap GlobalPair
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k)

set_option quotPrecheck false
local notation "r" => ((F.restriction hjk).comp (F.restriction hij))
local notation "h0" => (H.obj i)
local notation "k0" => (K.obj i)
local notation "h2" => (H.obj k)
local notation "s02" => (S.restriction (lt_trans hij hjk))
local notation "k2" => (K.obj k)
local notation "t02" => (T.restriction (lt_trans hij hjk))
local notation "fc" => (F.comparison hij hjk).hom
local notation "he" => (H.edge (lt_trans hij hjk)).hom
local notation "ke" => (K.edge (lt_trans hij hjk)).hom

def firstFace : leftDirect ((rawCompose H.toRawMap K.toRawMap).triangle hij hjk) ≅
    middleRoute H.toRawMap K hij hjk := by
  let q := rebase (postTrans k0 he)
    (comp_assoc (F.restriction (lt_trans hij hjk)) h0 k0)
    (comp_assoc h2 s02 k0) rfl rfl
  let edge := edgeNormalization (F.restriction (lt_trans hij hjk)) s02 t02
    h2 h0 k2 k0 (H.edge (lt_trans hij hjk)) (K.edge (lt_trans hij hjk))
  let split := rebase_comp (postTrans k0 (postTrans h0 fc)) (postTrans k0 he)
    (comp_assoc r h0 k0)
    (comp_assoc (F.restriction (lt_trans hij hjk)) h0 k0)
    (comp_assoc h2 s02 k0) rfl rfl rfl
  let collect := rebaseIso (comp_assoc r h0 k0) (comp_assoc h2 s02 k0) rfl rfl
    (postComp k0 (postTrans h0 fc) he).symm
  let face := rebaseIso (comp_assoc r h0 k0) (comp_assoc h2 s02 k0) rfl rfl
    ((post k0).map₂Iso (H.pair hij hjk))
  exact whiskerLeftIso _ edge ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightIso (postPost h0 k0 fc).symm q ≪≫
      eqToIso split.symm ≪≫ collect ≪≫ face) (remainder H.toRawMap K hij hjk)
end GlobalPairTriangle

namespace GlobalPair
open CategoryTheory Bicategory SquareKit
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]

theorem pre_rebase (R : Pseudofunctor A B) {F G F' G' : Pseudofunctor B C}
    (a : F ⟶ G) (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor) :
    preTrans R (rebase a eF eG pF pG) =
      rebase (preTrans R a) (congrArg (fun X => R.comp X) eF)
        (congrArg (fun X => R.comp X) eG)
        (congrArg (fun X => R.toPrelaxFunctor.comp X) pF)
        (congrArg (fun X => R.toPrelaxFunctor.comp X) pG) := by
  cases eF; cases eG; cases F; cases G; cases R
  rfl

theorem post_rebase (R : Pseudofunctor B C) {F G F' G' : Pseudofunctor A B}
    (a : F ⟶ G) (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor) :
    postTrans R (rebase a eF eG pF pG) =
      rebase (postTrans R a) (congrArg (fun X => X.comp R) eF)
        (congrArg (fun X => X.comp R) eG)
        (congrArg (fun X => X.comp R.toPrelaxFunctor) pF)
        (congrArg (fun X => X.comp R.toPrelaxFunctor) pG) := by
  cases eF; cases eG; cases F; cases G; cases R
  rfl
end GlobalPair

namespace GlobalPairClean
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap IndexedMapComposition
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open FiniteHigherMap GlobalPair
variable {I : Type} [PartialOrder I] {F S : IndexedDiagram.Core I}
  (H : RawMap F S) {i j k : I} (hij : i < j) (hjk : j < k)

def pair (M : PairData F S) :
    leftDirect (M.toRawMap.triangle hij hjk) ≅ pasted M.toRawMap hij hjk :=
  M.pair hij hjk ≪≫ pastedNormalization M.toRawMap hij hjk
end GlobalPairClean

namespace Interchanger
open CategoryTheory Bicategory SquareKit
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
variable {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  {F G : Pseudofunctor A B} {H K : Pseudofunctor B C}

def exchange (a : F ⟶ G) (b : H ⟶ K) :
    postTrans H a ≫ preTrans G b ≅ preTrans F b ≫ postTrans K a :=
  Pseudofunctor.StrongTrans.isoMk (fun x => b.naturality (a.app x)) (by
    intro x y f
    have q := b.naturality_naturality (a.naturality f).hom
    have h := congrArg (fun z =>
      ((α_ (H.map (F.map f)) (H.map (a.app y)) (b.app (G.obj y))).inv ≫
        (H.mapComp (F.map f) (a.app y)).inv ▷ b.app (G.obj y)) ≫ z ≫
      (b.app (F.obj x) ◁ (K.mapComp (a.app x) (G.map f)).hom ≫
        (α_ (b.app (F.obj x)) (K.map (a.app x)) (K.map (G.map f))).inv)) q.symm
    dsimp +instances [postTrans, preTrans, Pseudofunctor.comp]
    simp [Category.assoc, b.naturality_comp_hom, -comp_whiskerRight,
      ← whiskerLeft_comp] at h
    simpa only [comp_whiskerRight, whiskerLeft_comp, Category.assoc] using h)
end Interchanger

namespace GlobalPair
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
theorem rebase_triple {F G H J F' G' H' J' : Pseudofunctor A B}
    (a : F ⟶ G) (b : G ⟶ H) (c : H ⟶ J)
    (eF : F = F') (eG : G = G') (eH : H = H') (eJ : J = J')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    (pH : H.toPrelaxFunctor = H'.toPrelaxFunctor)
    (pJ : J.toPrelaxFunctor = J'.toPrelaxFunctor) :
    rebase (a ≫ b ≫ c) eF eJ pF pJ =
      rebase a eF eG pF pG ≫ rebase b eG eH pG pH ≫ rebase c eH eJ pH pJ := by
  rw [rebase_comp a (b ≫ c) eF eG eJ pF pG pJ,
    rebase_comp b c eG eH eJ pG pH pJ]
end GlobalPair

namespace GlobalPair
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
theorem shift_triple {F G H J G' : Pseudofunctor A B}
    (a : F ⟶ G) (b : G ⟶ H) (c : H ⟶ J) (e : G = G')
    (p : G.toPrelaxFunctor = G'.toPrelaxFunctor) :
    a ≫ b ≫ c = rebase a rfl e rfl p ≫ rebase b e rfl p rfl ≫ c := by
  cases e; cases F; cases G; cases H
  rfl
end GlobalPair

namespace GlobalPairAssembly
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap IndexedMapComposition
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open FiniteHigherMap GlobalPair
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : RawMap F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k)
set_option quotPrecheck false
local notation "r12" => (F.restriction hjk)
local notation "r01" => (F.restriction hij)
local notation "s12" => (S.restriction hjk)
local notation "s01" => (S.restriction hij)
local notation "s02" => (S.restriction (lt_trans hij hjk))
local notation "t01" => (T.restriction hij)
local notation "t12" => (T.restriction hjk)
local notation "t02" => (T.restriction (lt_trans hij hjk))
local notation "h0" => (H.obj i)
local notation "h1" => (H.obj j)
local notation "h2" => (H.obj k)
local notation "k0" => (K.obj i)
local notation "k1" => (K.obj j)
local notation "k2" => (K.obj k)
local notation "he01" => (H.edge hij).hom
local notation "he12" => (H.edge hjk).hom
local notation "ke01" => (K.edge hij).hom
local notation "ke12" => (K.edge hjk).hom

def u : ((r12).comp r01).comp ((h0).comp k0) ⟶
    ((r12).comp h1).comp ((s01).comp k0) :=
  rebase (preTrans r12 (postTrans k0 he01))
    (by simp only [comp_assoc]) (by simp only [comp_assoc]) rfl rfl

def v := postTrans ((s01).comp k0) he12

def w : ((h2).comp s12).comp ((s01).comp k0) ⟶ (h2).comp ((s02).comp k0) :=
  rebase (preTrans h2 (postTrans k0 (S.comparison hij hjk).hom))
    (by simp only [comp_assoc]) rfl rfl rfl

def x := preTrans ((h2).comp s12) ke01

def y : ((h2).comp s12).comp ((k1).comp t01) ⟶
    ((h2).comp k2).comp ((t12).comp t01) :=
  rebase (preTrans h2 (postTrans t01 ke12))
    (by simp only [comp_assoc]) (by simp only [comp_assoc]) rfl rfl

def z := preTrans ((h2).comp k2) (T.comparison hij hjk).hom

def r := preTrans ((r12).comp h1) ke01

def s := postTrans ((k1).comp t01) he12

def hU := rebase (postTrans k0 (GlobalPairClean.first H hij hjk))
  (comp_assoc ((r12).comp r01) h0 k0)
  (comp_assoc ((r12).comp h1) s01 k0) rfl rfl

def hV := rebase (postTrans k0 (GlobalPairClean.second H hij hjk))
  (comp_assoc ((r12).comp h1) s01 k0)
  (show ((h2).comp ((s12).comp s01)).comp k0 =
    ((h2).comp s12).comp ((s01).comp k0) by simp only [comp_assoc]) rfl rfl

def hW := rebase (postTrans k0 (GlobalPairClean.third H hij hjk))
  (show ((h2).comp ((s12).comp s01)).comp k0 =
    ((h2).comp s12).comp ((s01).comp k0) by simp only [comp_assoc])
  (comp_assoc h2 s02 k0) rfl rfl

def hUnorm : hU H K hij hjk ≅ u H K hij hjk :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b f
    dsimp [hU, u, GlobalPairClean.first, rebase, ConstantIndexedCone.rebase, postTrans, preTrans]
    simp)

def hVnorm : hV H K hij hjk ≅ v H K hij hjk :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b f
    dsimp [hV, v, GlobalPairClean.second, rebase, ConstantIndexedCone.rebase, postTrans, preTrans, Pseudofunctor.comp]
    simp [(k0).map₂_iso_inv, Category.assoc])

def hWnorm : hW H K hij hjk ≅ w H K hij hjk :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b f
    dsimp [hW, w, GlobalPairClean.third, rebase, ConstantIndexedCone.rebase, postTrans, preTrans]
    simp)

def hNormalized :
    rebase (postTrans k0 (GlobalPairClean.pasted H hij hjk))
      (comp_assoc ((r12).comp r01) h0 k0) (comp_assoc h2 s02 k0) rfl rfl ≅
    u H K hij hjk ≫ v H K hij hjk ≫ w H K hij hjk := by
  let a := GlobalPairClean.first H hij hjk
  let b := GlobalPairClean.second H hij hjk
  let c := GlobalPairClean.third H hij hjk
  let m := postComp k0 a (b ≫ c) ≪≫ whiskerLeftIso _ (postComp k0 b c)
  let q := rebaseIso (comp_assoc ((r12).comp r01) h0 k0)
    (comp_assoc h2 s02 k0) rfl rfl m
  let eqn := rebase_triple (postTrans k0 a) (postTrans k0 b) (postTrans k0 c)
    (comp_assoc ((r12).comp r01) h0 k0)
    (comp_assoc ((r12).comp h1) s01 k0)
    (show ((h2).comp ((s12).comp s01)).comp k0 =
      ((h2).comp s12).comp ((s01).comp k0) by simp only [comp_assoc])
    (comp_assoc h2 s02 k0) rfl rfl rfl rfl
  exact q ≪≫ eqToIso eqn ≪≫
    whiskerRightIso (hUnorm H K hij hjk) _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (hVnorm H K hij hjk) _ ≪≫
      whiskerLeftIso _ (hWnorm H K hij hjk))

def kStart := rebase (preTrans h2 (leftDirect (K.toRawMap.triangle hij hjk)))
  (show (h2).comp (((s12).comp s01).comp k0) =
    ((h2).comp s12).comp ((s01).comp k0) by simp only [comp_assoc])
  (comp_assoc h2 k2 t02).symm rfl rfl

def kStartSplit : kStart H K hij hjk ≅
    w H K hij hjk ≫ GlobalPairTriangle.remainder H K hij hjk :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b f
    dsimp [kStart, w, GlobalPairTriangle.remainder, leftDirect, RawMap.triangle,
      rebase, ConstantIndexedCone.rebase, preTrans, triangleDiagram]
    simp)

def kNormalized :
    rebase (preTrans h2 (GlobalPairClean.pasted K.toRawMap hij hjk))
      (show (h2).comp (((s12).comp s01).comp k0) =
        ((h2).comp s12).comp ((s01).comp k0) by simp only [comp_assoc])
      (comp_assoc h2 k2 t02).symm rfl rfl ≅
    x H K hij hjk ≫ y H K hij hjk ≫ z H K hij hjk :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b f
    dsimp [GlobalPairClean.pasted, GlobalPairClean.first, GlobalPairClean.second,
      GlobalPairClean.third, x, y, z, rebase, ConstantIndexedCone.rebase, preTrans]
    simp)

def kFace : w H K hij hjk ≫ GlobalPairTriangle.remainder H K hij hjk ≅
    x H K hij hjk ≫ y H K hij hjk ≫ z H K hij hjk :=
  (kStartSplit H K hij hjk).symm ≪≫
    rebaseIso (show (h2).comp (((s12).comp s01).comp k0) =
        ((h2).comp s12).comp ((s01).comp k0) by simp only [comp_assoc])
      (comp_assoc h2 k2 t02).symm rfl rfl
      ((pre h2).map₂Iso (GlobalPairClean.pair hij hjk K)) ≪≫
    kNormalized H K hij hjk

def beforeExchange := u H K hij hjk ≫ v H K hij hjk ≫
  x H K hij hjk ≫ y H K hij hjk ≫ z H K hij hjk

def afterExchange := u H K hij hjk ≫ r H K hij hjk ≫
  s H K hij hjk ≫ y H K hij hjk ≫ z H K hij hjk

def middleFace : GlobalPairTriangle.middleRoute H K hij hjk ≅ beforeExchange H K hij hjk :=
  whiskerRightIso (rebaseIso (comp_assoc ((r12).comp r01) h0 k0)
    (comp_assoc h2 s02 k0) rfl rfl
    ((post k0).map₂Iso (GlobalPairClean.pastedNormalization H hij hjk))) _ ≪≫
  whiskerRightIso (hNormalized H K hij hjk) _ ≪≫ (α_ _ _ _) ≪≫
    whiskerLeftIso _ ((α_ _ _ _) ≪≫ whiskerLeftIso _ (kFace H K hij hjk))

def exchangeFace : beforeExchange H K hij hjk ≅ afterExchange H K hij hjk :=
  whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
    whiskerRightIso (Interchanger.exchange he12 ke01) _ ≪≫ (α_ _ _ _))

def tf (a : (r01).comp ((h0).comp k0) ⟶ ((h1).comp k1).comp t01) :
    ((r12).comp r01).comp ((h0).comp k0) ⟶ ((r12).comp h1).comp ((k1).comp t01) :=
  rebase (preTrans r12 a)
    (comp_assoc r12 r01 ((h0).comp k0)).symm
    (by simp only [comp_assoc]) rfl rfl

def ts (a : (r12).comp ((h1).comp k1) ⟶ ((h2).comp k2).comp t12) :
    ((r12).comp h1).comp ((k1).comp t01) ⟶ ((h2).comp k2).comp ((t12).comp t01) :=
  rebase (postTrans t01 a) (by simp only [comp_assoc])
    (comp_assoc ((h2).comp k2) t12 t01) rfl rfl

def nij := normalizedEdge r01 s01 t01 h1 h0 k1 k0 (H.edge hij) (K.edge hij)
def njk := normalizedEdge r12 s12 t12 h2 h1 k2 k1 (H.edge hjk) (K.edge hjk)

def targetNormalized := tf H K hij hjk (nij H K hij) ≫
  ts H K hij hjk (njk H K hjk) ≫ z H K hij hjk

def targetFace :
    leftPasted ((rawCompose H K.toRawMap).triangle hij hjk) ≅
      targetNormalized H K hij hjk := by
  let M := rawCompose H K.toRawMap
  let a := GlobalPairClean.first M hij hjk
  let b := GlobalPairClean.second M hij hjk
  let c := GlobalPairClean.third M hij hjk
  let e : ((r12).comp ((h1).comp k1)).comp t01 =
      ((r12).comp h1).comp ((k1).comp t01) := by simp only [comp_assoc]
  let sh := shift_triple a b c e rfl
  let m := rebaseIso (comp_assoc r12 r01 ((h0).comp k0)).symm
    (show (r12).comp (((h1).comp k1).comp t01) =
      ((r12).comp h1).comp ((k1).comp t01) by simp only [comp_assoc]) rfl rfl
      ((pre r12).map₂Iso (edgeNormalization r01 s01 t01 h1 h0 k1 k0 (H.edge hij) (K.edge hij)))
  let n := rebaseIso
    (show ((r12).comp ((h1).comp k1)).comp t01 =
      ((r12).comp h1).comp ((k1).comp t01) by simp only [comp_assoc])
    (comp_assoc ((h2).comp k2) t12 t01) rfl rfl
      ((post t01).map₂Iso (edgeNormalization r12 s12 t12 h2 h1 k2 k1 (H.edge hjk) (K.edge hjk)))
  refine GlobalPairClean.pastedNormalization M hij hjk ≪≫ eqToIso sh ≪≫ ?_
  have mm : rebase a rfl e rfl rfl ≅ tf H K hij hjk (nij H K hij) := by
    exact eqToIso (rebase_rebase _ _ _ _ _ _ _ _ _) ≪≫ m
  have nn : rebase b e rfl rfl rfl ≅ ts H K hij hjk (njk H K hjk) := by
    exact eqToIso (rebase_rebase _ _ _ _ _ _ _ _ _) ≪≫ n
  exact whiskerRightIso mm _ ≪≫ whiskerLeftIso _ (whiskerRightIso nn c)

def tfNorm : tf H K hij hjk (nij H K hij) ≅ u H K hij hjk ≫ r H K hij hjk :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b f
    dsimp [tf, nij, normalizedEdge, u, r, rebase, ConstantIndexedCone.rebase, preTrans, postTrans]
    simp)

def tsNorm : ts H K hij hjk (njk H K hjk) ≅ s H K hij hjk ≫ y H K hij hjk :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => (t01).mapComp _ _) (by
    intro a b f
    dsimp [ts, njk, normalizedEdge, s, y, rebase, ConstantIndexedCone.rebase, preTrans, postTrans, Pseudofunctor.comp]
    simp [(t01).map₂_iso_inv, Category.assoc])

def targetExpanded : targetNormalized H K hij hjk ≅ afterExchange H K hij hjk :=
  whiskerRightIso (tfNorm H K hij hjk) _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (tsNorm H K hij hjk) _) ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (α_ _ _ _))

end GlobalPairAssembly
namespace GlobalPairAssembly
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap IndexedMapComposition
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open FiniteHigherMap GlobalPair
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k)
def globalPair : leftDirect ((rawCompose H.toRawMap K.toRawMap).triangle hij hjk) ≅
    leftPasted ((rawCompose H.toRawMap K.toRawMap).triangle hij hjk) :=
  GlobalPairTriangle.firstFace H K hij hjk ≪≫ middleFace H.toRawMap K hij hjk ≪≫
    exchangeFace H.toRawMap K hij hjk ≪≫ (targetExpanded H.toRawMap K hij hjk).symm ≪≫
    (targetFace H.toRawMap K hij hjk).symm

end GlobalPairAssembly

namespace GlobalPairAssembly
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedMap IndexedMapComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}

def composePairs (H : PairData F S) (K : PairData S T) : PairData F T where
  toRawMap := rawCompose H.toRawMap K.toRawMap
  pair := globalPair H K

theorem composePairs_raw (H : PairData F S) (K : PairData S T) :
    (composePairs H K).toRawMap = rawCompose H.toRawMap K.toRawMap := rfl
end GlobalPairAssembly

namespace PairCompositionComponent
open CategoryTheory Bicategory SquareKit HigherCategory
open scoped Pseudofunctor.StrongTrans
open IndexedDiagram IndexedMap IndexedMapTriple IndexedMapComposition FiniteHigherCell
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k)
set_option quotPrecheck false
local notation "k0" => (K.obj i)
local notation "t01" => (T.restriction hij)
local notation "hc" => ((H.obj i).map ((F.comparison hij hjk).hom.app x))
local notation "he01" => ((H.edge hij).hom.app ((F.restriction hjk).obj x))
local notation "he02" => ((H.edge (lt_trans hij hjk)).hom.app x)
local notation "he12" => ((H.edge hjk).hom.app x)
local notation "ke01" => ((K.edge hij).hom.app ((H.obj j).obj ((F.restriction hjk).obj x)))
local notation "ke02" => ((K.edge (lt_trans hij hjk)).hom.app ((H.obj k).obj x))
local notation "ke12" => ((K.edge hjk).hom.app ((H.obj k).obj x))
local notation "sc" => ((S.comparison hij hjk).hom.app ((H.obj k).obj x))
local notation "she12" => ((S.restriction hij).map ((H.edge hjk).hom.app x))
local notation "tc" => ((T.comparison hij hjk).hom.app ((K.obj k).obj ((H.obj k).obj x)))

def normalizedSource := (k0).map hc ≫ ((k0).map he02 ≫ ke02)
def normalizedTarget := ((k0).map he01 ≫ ke01) ≫
  ((t01).map ((K.obj j).map he12 ≫ ke12) ≫ tc)

def normalizedPair : normalizedSource H K hij hjk x ≅ normalizedTarget H K hij hjk x :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (mapSquare (k0) (chi H hij hjk x)) _ ≪≫
    whiskerRightIso (whiskerLeftIso _ ((k0).mapComp _ _)) _ ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso _ ((α_ _ _ _) ≪≫
      whiskerLeftIso _ (chi K hij hjk ((H.obj k).obj x)) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso ((K.edge hij).hom.naturality he12) _ ≪≫
      (α_ _ _ _)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso ((t01).mapComp _ _).symm _)

def component :
    ((H.obj i).comp (K.obj i)).map ((F.comparison hij hjk).hom.app x) ≫
      ((rawCompose H.toRawMap K.toRawMap).edge (lt_trans hij hjk)).hom.app x ≅
    ((rawCompose H.toRawMap K.toRawMap).edge hij).hom.app ((F.restriction hjk).obj x) ≫
      (T.restriction hij).map (((rawCompose H.toRawMap K.toRawMap).edge hjk).hom.app x) ≫ tc :=
  whiskerLeftIso _ (composeApp H.toRawMap K.toRawMap (lt_trans hij hjk) x) ≪≫
    normalizedPair H K hij hjk x ≪≫
    whiskerRightIso (composeApp H.toRawMap K.toRawMap hij ((F.restriction hjk).obj x)).symm _ ≪≫
    whiskerLeftIso _ (whiskerRightIso
      ((T.restriction hij).map₂Iso (composeApp H.toRawMap K.toRawMap hjk x).symm) _)
end PairCompositionComponent

end SquareKit.FiniteOverlap
