import SquareKit.FiniteOverlap.PairComposition

/-! Component formula for the composite pair modification. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace GlobalPairEvaluation
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
variable {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  {P Q R : Pseudofunctor A B}

theorem appIso_trans {a b c : P ⟶ Q} (m : a ≅ b) (n : b ≅ c) (x : A) :
    appIso (m ≪≫ n) x = appIso m x ≪≫ appIso n x := rfl

theorem appIso_symm {a b : P ⟶ Q} (m : a ≅ b) (x : A) :
    appIso m.symm x = (appIso m x).symm := rfl

theorem appIso_whiskerLeft (a : P ⟶ Q) {b c : Q ⟶ R} (m : b ≅ c) (x : A) :
    appIso (whiskerLeftIso a m) x = whiskerLeftIso (a.app x) (appIso m x) := rfl

theorem appIso_whiskerRight {a b : P ⟶ Q} (m : a ≅ b) (c : Q ⟶ R) (x : A) :
    appIso (whiskerRightIso m c) x = whiskerRightIso (appIso m x) (c.app x) := rfl

theorem appIso_associator {S : Pseudofunctor A B} (a : P ⟶ Q) (b : Q ⟶ R)
    (c : R ⟶ S) (x : A) : appIso (α_ a b c) x = α_ (a.app x) (b.app x) (c.app x) := rfl

theorem appIso_isoMk {a b : P ⟶ Q} (m : ∀ x, a.app x ≅ b.app x)
    (h : ∀ {x y : A} (f : x ⟶ y), P.map f ◁ (m y).hom ≫ (b.naturality f).hom =
      (a.naturality f).hom ≫ (m x).hom ▷ Q.map f) (x : A) :
    appIso (Pseudofunctor.StrongTrans.isoMk m h) x = m x := by
  apply Iso.ext
  rfl

theorem appIso_post (S : Pseudofunctor B C) {a b : P ⟶ Q} (m : a ≅ b) (x : A) :
    appIso ((post S).map₂Iso m) x = S.map₂Iso (appIso m x) := rfl

theorem appIso_pre (S : Pseudofunctor C A) {a b : P ⟶ Q} (m : a ≅ b) (x : C) :
    appIso ((pre S).map₂Iso m) x = appIso m (S.obj x) := rfl

theorem appIso_eqToIso {a b : P ⟶ Q} (e : a = b) (x : A) :
    appIso (eqToIso e) x = eqToIso (congrArg (fun t : P ⟶ Q => t.app x) e) := by
  cases e
  rfl
end GlobalPairEvaluation

namespace GlobalTransportEvaluation
open CategoryTheory Bicategory SquareKit GlobalPair FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

theorem appIso_eqToIso_trans {P Q : Pseudofunctor A B} {a b c : P ⟶ Q}
    (h : a = b) (m : b ≅ c) (x : A) :
    HEq (appIso (eqToIso h ≪≫ m) x) (appIso m x) := by
  cases h
  simp

theorem transportLeft_app {F G H : Pseudofunctor A B} (e : F = G)
    (p : F.toPrelaxFunctor = G.toPrelaxFunctor) (a : G ⟶ H) (x : A) :
    HEq (appIso (transportLeft e p a) x) (λ_ (a.app x)) := by
  cases e
  cases F
  cases H
  apply heq_of_eq
  apply Iso.ext
  simp [transportLeft, appIso, ConstantIndexedCone.rebase]

theorem transportRight_app {F G H : Pseudofunctor A B} (a : F ⟶ G) (e : G = H)
    (p : G.toPrelaxFunctor = H.toPrelaxFunctor) (x : A) :
    HEq (appIso (transportRight a e p) x) (ρ_ (a.app x)) := by
  cases e
  cases F
  cases G
  apply heq_of_eq
  apply Iso.ext
  simp [transportRight, appIso, ConstantIndexedCone.rebase]
theorem fiveTransport_app {F G H F' G' H' : Pseudofunctor A B}
    (a : F ⟶ G) (b : G' ⟶ H) (eF : F = F') (eG : G = G') (eH : H = H')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    (pH : H.toPrelaxFunctor = H'.toPrelaxFunctor) (x : A) :
    HEq (appIso (fiveTransport a b eF eG eH pF pG pH) x)
      ((λ_ (a.app x ≫ 𝟙 (G.obj x) ≫ (rebase b eG.symm rfl pG.symm rfl).app x ≫ 𝟙 (H.obj x))) ≪≫
        whiskerLeftIso (a.app x) ((λ_ ((rebase b eG.symm rfl pG.symm rfl).app x ≫ 𝟙 (H.obj x))) ≪≫ (ρ_ ((rebase b eG.symm rfl pG.symm rfl).app x)))) := by
  cases eF
  cases eG
  cases eH
  cases F
  cases G
  cases H
  apply heq_of_eq
  apply Iso.ext
  dsimp +instances [fiveTransport, transportSandwich, transportLeft, transportRight,
    appIso, rebase, ConstantIndexedCone.rebase, Pseudofunctor.StrongTrans.isoMk]
  bicategory
end GlobalTransportEvaluation

namespace GenericEdgeEvaluation
open CategoryTheory Bicategory SquareKit GlobalPair GlobalTransportEvaluation FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {A B C D E G : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  [Bicategory.{0,0} C] [Bicategory.{0,0} D] [Bicategory.{0,0} E] [Bicategory.{0,0} G]
  (R : Pseudofunctor A B) (S : Pseudofunctor C D) (U : Pseudofunctor E G)
  (hTop : Pseudofunctor A C) (hBottom : Pseudofunctor B D)
  (kTop : Pseudofunctor C E) (kBottom : Pseudofunctor D G)
  (e : Bicategory.Equivalence (R.comp hBottom) (hTop.comp S))
  (d : Bicategory.Equivalence (S.comp kBottom) (kTop.comp U)) (x : A)
set_option quotPrecheck false
local notation "ka" => kBottom.map (e.hom.app x)
local notation "kb" => d.hom.app (hTop.obj x)
theorem edge_heq :
    HEq (appIso (edgeNormalization R S U hTop hBottom kTop kBottom e d) x)
      ((λ_ (ka ≫ 𝟙 _ ≫ kb ≫ 𝟙 _)) ≪≫ whiskerLeftIso ka ((λ_ (kb ≫ 𝟙 _)) ≪≫ (ρ_ kb))) := by
  unfold edgeNormalization
  refine (appIso_eqToIso_trans _ _ x).trans ?_
  exact fiveTransport_app (postTrans kBottom e.hom) (preTrans hTop d.hom)
    (comp_assoc R hBottom kBottom) (comp_assoc hTop S kBottom)
    (comp_assoc hTop kTop U).symm rfl rfl rfl x
end GenericEdgeEvaluation

namespace RootTypedEdge
open CategoryTheory Bicategory SquareKit GlobalPair GlobalTransportEvaluation
open IndexedDiagram IndexedMap IndexedMapComposition FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : RawMap F S) (K : RawMap S T) {i j : I} (hij : i < j) (x : F.fiber j)
set_option quotPrecheck false
local notation "ka" => (K.obj i).map ((H.edge hij).hom.app x)
local notation "kb" => (K.edge hij).hom.app ((H.obj j).obj x)

theorem edge_heq :
    HEq (appIso (edgeNormalization (F.restriction hij) (S.restriction hij) (T.restriction hij)
      (H.obj j) (H.obj i) (K.obj j) (K.obj i) (H.edge hij) (K.edge hij)) x)
      ((λ_ (ka ≫ 𝟙 _ ≫ kb ≫ 𝟙 _)) ≪≫ whiskerLeftIso ka ((λ_ (kb ≫ 𝟙 _)) ≪≫ (ρ_ kb))) := by
  exact GenericEdgeEvaluation.edge_heq (F.restriction hij) (S.restriction hij) (T.restriction hij)
    (H.obj j) (H.obj i) (K.obj j) (K.obj i) (H.edge hij) (K.edge hij) x

theorem composeApp_heq :
    HEq (composeApp H K hij x)
      ((λ_ (ka ≫ 𝟙 _ ≫ kb ≫ 𝟙 _)) ≪≫ whiskerLeftIso ka ((λ_ (kb ≫ 𝟙 _)) ≪≫ (ρ_ kb))) := by
  unfold composeApp
  exact cast_heq _ _

theorem edge_component :
    appIso (edgeNormalization (F.restriction hij) (S.restriction hij) (T.restriction hij)
      (H.obj j) (H.obj i) (K.obj j) (K.obj i) (H.edge hij) (K.edge hij)) x =
    composeApp H K hij x :=
  eq_of_heq ((edge_heq H K hij x).trans (composeApp_heq H K hij x).symm)
end RootTypedEdge

namespace GlobalPairResolvedEvaluation
open CategoryTheory Bicategory SquareKit GlobalPair FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

theorem rebase_app {F G F' G' : Pseudofunctor A B} (a : F ⟶ G)
    (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor) (x : A) :
    HEq ((rebase a eF eG pF pG).app x) (a.app x) := by
  cases F; cases G; cases F'; cases G'; cases pF; cases pG
  rfl

theorem rebaseIso_app {F G F' G' : Pseudofunctor A B}
    (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    {a b : F ⟶ G} (m : a ≅ b) (x : A) :
    HEq (appIso (rebaseIso eF eG pF pG m) x) (appIso m x) := by
  cases F; cases G; cases F'; cases G'; cases pF; cases pG
  apply heq_of_eq
  apply Iso.ext
  rfl

theorem eqToIso_app {F G : Pseudofunctor A B} {a b : F ⟶ G} (e : a = b) (x : A) :
    HEq (appIso (eqToIso e) x) (Iso.refl (a.app x)) := by
  cases e
  rfl
end GlobalPairResolvedEvaluation

namespace GlobalPairResolvedFirstFace
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairEvaluation GlobalPairResolvedEvaluation
open IndexedDiagram IndexedMap IndexedMapComposition FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k)
set_option quotPrecheck false
local notation "k0" => (K.obj i)
local notation "hc" => (H.obj i).map ((F.comparison hij hjk).hom.app x)
local notation "he" => (H.edge (lt_trans hij hjk)).hom.app x
local notation "ke" => (K.edge (lt_trans hij hjk)).hom.app ((H.obj k).obj x)

theorem firstFace_component :
    appIso (GlobalPairTriangle.firstFace H K hij hjk) x =
      whiskerLeftIso ((k0).map hc) (composeApp H.toRawMap K.toRawMap (lt_trans hij hjk) x) ≪≫
      (α_ ((k0).map hc) ((k0).map he) ke).symm ≪≫
      whiskerRightIso (((k0).mapComp hc he).symm ≪≫ (k0).map₂Iso (appIso (H.pair hij hjk) x)) ke := by
  let eF := comp_assoc ((F.restriction hjk).comp (F.restriction hij)) (H.obj i) (K.obj i)
  let eG := comp_assoc (H.obj k) (S.restriction (lt_trans hij hjk)) (K.obj i)
  let eM := comp_assoc (F.restriction (lt_trans hij hjk)) (H.obj i) (K.obj i)
  let split := rebase_comp (postTrans (K.obj i) (postTrans (H.obj i) (F.comparison hij hjk).hom))
    (postTrans (K.obj i) (H.edge (lt_trans hij hjk)).hom) eF eM eG rfl rfl rfl
  have hs := eq_of_heq (eqToIso_app split.symm x)
  have hp := eq_of_heq (rebaseIso_app eF eG rfl rfl ((post (K.obj i)).map₂Iso (H.pair hij hjk)) x)
  have hc' := eq_of_heq (rebaseIso_app eF eG rfl rfl
    (postComp (K.obj i) (postTrans (H.obj i) (F.comparison hij hjk).hom)
      (H.edge (lt_trans hij hjk)).hom).symm x)
  have hpp : appIso (postPost (H.obj i) (K.obj i) (F.comparison hij hjk).hom) x =
      Iso.refl ((K.obj i).map hc) := by apply Iso.ext; rfl
  simp only [GlobalPairTriangle.firstFace, appIso_trans, appIso_whiskerLeft,
    appIso_whiskerRight, appIso_symm, appIso_associator]
  erw [RootTypedEdge.edge_component H.toRawMap K.toRawMap (lt_trans hij hjk) x]
  rw [hs, hp, hc', hpp]
  dsimp only [rawCompose, RawMap.triangle, triangleDiagram, postTrans, preTrans,
    GlobalPairTriangle.remainder, rebase, ConstantIndexedCone.rebase]
  apply Iso.ext
  simp [appIso, postComp]
  rfl

def firstFaceComponentFormula :=
  whiskerLeftIso ((k0).map hc) (composeApp H.toRawMap K.toRawMap (lt_trans hij hjk) x) ≪≫
      (α_ ((k0).map hc) ((k0).map he) ke).symm ≪≫
      whiskerRightIso (((k0).mapComp hc he).symm ≪≫ (k0).map₂Iso (appIso (H.pair hij hjk) x)) ke

theorem firstFaceComponentFormula_eq : appIso (GlobalPairTriangle.firstFace H K hij hjk) x = firstFaceComponentFormula H K hij hjk x :=
  firstFace_component H K hij hjk x
end GlobalPairResolvedFirstFace

namespace GlobalPairResolvedMiddle
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairEvaluation GlobalPairResolvedEvaluation
open IndexedDiagram IndexedMap IndexedMapTriple IndexedMapComposition FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition GlobalPairAssembly
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k)
set_option quotPrecheck false
local notation "k0" => (K.obj i)
local notation "ha" => (H.edge hij).hom.app ((F.restriction hjk).obj x)
local notation "hb" => (S.restriction hij).map ((H.edge hjk).hom.app x)
local notation "hc" => (S.comparison hij hjk).hom.app ((H.obj k).obj x)

theorem hNormalized_component : appIso (hNormalized H.toRawMap K hij hjk) x =
    (k0).mapComp ha (hb ≫ hc) ≪≫ whiskerLeftIso ((k0).map ha) ((k0).mapComp hb hc) := by
  let a := GlobalPairClean.first H.toRawMap hij hjk
  let b := GlobalPairClean.second H.toRawMap hij hjk
  let c := GlobalPairClean.third H.toRawMap hij hjk
  let eF := comp_assoc ((F.restriction hjk).comp (F.restriction hij)) (H.obj i) (K.obj i)
  let eG := comp_assoc ((F.restriction hjk).comp (H.obj j)) (S.restriction hij) (K.obj i)
  let eH : ((H.obj k).comp ((S.restriction hjk).comp (S.restriction hij))).comp (K.obj i) =
      ((H.obj k).comp (S.restriction hjk)).comp ((S.restriction hij).comp (K.obj i)) := by simp only [comp_assoc]
  let eJ := comp_assoc (H.obj k) (S.restriction (lt_trans hij hjk)) (K.obj i)
  let m := postComp (K.obj i) a (b ≫ c) ≪≫ whiskerLeftIso _ (postComp (K.obj i) b c)
  let eqn := rebase_triple (postTrans (K.obj i) a) (postTrans (K.obj i) b) (postTrans (K.obj i) c)
    eF eG eH eJ rfl rfl rfl rfl
  have hq := eq_of_heq (rebaseIso_app eF eJ rfl rfl m x)
  have hs := eq_of_heq (eqToIso_app eqn x)
  have hu : appIso (hUnorm H.toRawMap K hij hjk) x = Iso.refl _ := by apply Iso.ext; rfl
  have hv : appIso (hVnorm H.toRawMap K hij hjk) x = Iso.refl _ := by apply Iso.ext; rfl
  have hw : appIso (hWnorm H.toRawMap K hij hjk) x = Iso.refl _ := by apply Iso.ext; rfl
  simp only [hNormalized, appIso_trans, appIso_whiskerLeft, appIso_whiskerRight]
  rw [hq, hs, hu, hv, hw]
  apply Iso.ext
  simp only [m, appIso, postComp]
  dsimp +instances [a, b, c, GlobalPairClean.first, GlobalPairClean.second, GlobalPairClean.third,
    hU, hV, hW, u, v, w, rebase, ConstantIndexedCone.rebase, postTrans, preTrans]
  simp

theorem kFace_component : appIso (kFace H.toRawMap K hij hjk) x = chi K hij hjk ((H.obj k).obj x) := by
  let eF : (H.obj k).comp (((S.restriction hjk).comp (S.restriction hij)).comp (K.obj i)) =
      ((H.obj k).comp (S.restriction hjk)).comp ((S.restriction hij).comp (K.obj i)) := by simp only [comp_assoc]
  let eG := (comp_assoc (H.obj k) (K.obj k) (T.restriction (lt_trans hij hjk))).symm
  have hp := eq_of_heq (rebaseIso_app eF eG rfl rfl
    ((pre (H.obj k)).map₂Iso (GlobalPairClean.pair hij hjk K)) x)
  have hs : appIso (kStartSplit H.toRawMap K hij hjk) x = Iso.refl _ := by apply Iso.ext; rfl
  have hn : appIso (kNormalized H.toRawMap K hij hjk) x = Iso.refl _ := by apply Iso.ext; rfl
  simp only [kFace, appIso_trans, appIso_symm]
  erw [hp, hs, hn]
  erw [appIso_pre]
  simp only [GlobalPairClean.pair, appIso_trans]
  erw [GlobalPairResolvedClean.clean_component]
  exact (by simp : (Iso.refl _).symm ≪≫
    (appIso (K.pair hij hjk) ((H.obj k).obj x) ≪≫
      leftPastedAppIso (triangleMap K hij hjk) ((H.obj k).obj x)) ≪≫ Iso.refl _ =
    appIso (K.pair hij hjk) ((H.obj k).obj x) ≪≫
      leftPastedAppIso (triangleMap K hij hjk) ((H.obj k).obj x))

end GlobalPairResolvedMiddle

namespace GlobalPairResolvedFaces
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairEvaluation GlobalPairResolvedEvaluation
open IndexedDiagram IndexedMap IndexedMapTriple IndexedMapComposition FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition GlobalPairAssembly
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k)
set_option quotPrecheck false
local notation "k0" => (K.obj i)
local notation "t01" => (T.restriction hij)
local notation "ha" => (H.edge hij).hom.app ((F.restriction hjk).obj x)
local notation "hb" => (S.restriction hij).map ((H.edge hjk).hom.app x)
local notation "hc" => (S.comparison hij hjk).hom.app ((H.obj k).obj x)
local notation "ke" => (K.edge (lt_trans hij hjk)).hom.app ((H.obj k).obj x)
local notation "ka" => (K.edge hij).hom.app ((H.obj j).obj ((F.restriction hjk).obj x))
local notation "kx" => (K.edge hij).hom.app ((S.restriction hjk).obj ((H.obj k).obj x))
local notation "he12" => (H.edge hjk).hom.app x
local notation "kh12" => (K.obj j).map he12
local notation "ke12" => (K.edge hjk).hom.app ((H.obj k).obj x)
local notation "tc" => (T.comparison hij hjk).hom.app ((K.obj k).obj ((H.obj k).obj x))

theorem middleFace_component : appIso (middleFace H.toRawMap K hij hjk) x =
    whiskerRightIso ((k0).map₂Iso (leftPastedAppIso (triangleMap H hij hjk) x)) ke ≪≫
    whiskerRightIso ((k0).mapComp ha (hb ≫ hc) ≪≫ whiskerLeftIso ((k0).map ha) ((k0).mapComp hb hc)) ke ≪≫
    (α_ ((k0).map ha) ((k0).map hb ≫ (k0).map hc) ke) ≪≫
    whiskerLeftIso ((k0).map ha) ((α_ ((k0).map hb) ((k0).map hc) ke) ≪≫
      whiskerLeftIso ((k0).map hb) (chi K hij hjk ((H.obj k).obj x))) := by
  let eF := comp_assoc ((F.restriction hjk).comp (F.restriction hij)) (H.obj i) (K.obj i)
  let eG := comp_assoc (H.obj k) (S.restriction (lt_trans hij hjk)) (K.obj i)
  have hp := eq_of_heq (rebaseIso_app eF eG rfl rfl
    ((post (K.obj i)).map₂Iso (GlobalPairClean.pastedNormalization H.toRawMap hij hjk)) x)
  simp only [middleFace, appIso_trans, appIso_whiskerLeft, appIso_whiskerRight, appIso_associator]
  erw [hp, appIso_post, GlobalPairResolvedClean.clean_component,
    GlobalPairResolvedMiddle.hNormalized_component, GlobalPairResolvedMiddle.kFace_component]
  rfl

theorem exchangeFace_component : appIso (exchangeFace H.toRawMap K hij hjk) x =
    whiskerLeftIso ((k0).map ha) ((α_ ((k0).map hb) kx ((t01).map ke12 ≫ tc)).symm ≪≫
      whiskerRightIso ((K.edge hij).hom.naturality he12) ((t01).map ke12 ≫ tc) ≪≫
      (α_ ka ((t01).map kh12) ((t01).map ke12 ≫ tc))) := by
  have he : appIso (Interchanger.exchange (H.edge hjk).hom (K.edge hij).hom) x =
      (K.edge hij).hom.naturality he12 := by apply Iso.ext; rfl
  simp only [exchangeFace, appIso_trans, appIso_whiskerLeft, appIso_whiskerRight,
    appIso_symm, appIso_associator]
  erw [he]
  rfl

theorem targetExpanded_component : appIso (targetExpanded H.toRawMap K hij hjk) x =
    whiskerLeftIso ((k0).map ha ≫ ka) (whiskerRightIso ((t01).mapComp kh12 ke12) tc) ≪≫
      (α_ ((k0).map ha) ka (((t01).map kh12 ≫ (t01).map ke12) ≫ tc)) ≪≫
      whiskerLeftIso ((k0).map ha) (whiskerLeftIso ka (α_ ((t01).map kh12) ((t01).map ke12) tc)) := by
  have hf : appIso (tfNorm H.toRawMap K hij hjk) x = Iso.refl _ := by apply Iso.ext; rfl
  have hs : appIso (tsNorm H.toRawMap K hij hjk) x = (t01).mapComp kh12 ke12 := by apply Iso.ext; rfl
  simp only [targetExpanded, appIso_trans, appIso_whiskerLeft, appIso_whiskerRight, appIso_associator]
  rw [hf, hs]
  apply Iso.ext
  dsimp +instances [tf, ts, nij, njk, normalizedEdge, u, r, s, y, z, rebase, ConstantIndexedCone.rebase, preTrans, postTrans]
  simp
  bicategory

def middleFaceComponentFormula :=
  whiskerRightIso ((k0).map₂Iso (leftPastedAppIso (triangleMap H hij hjk) x)) ke ≪≫
    whiskerRightIso ((k0).mapComp ha (hb ≫ hc) ≪≫ whiskerLeftIso ((k0).map ha) ((k0).mapComp hb hc)) ke ≪≫
    (α_ ((k0).map ha) ((k0).map hb ≫ (k0).map hc) ke) ≪≫
    whiskerLeftIso ((k0).map ha) ((α_ ((k0).map hb) ((k0).map hc) ke) ≪≫
      whiskerLeftIso ((k0).map hb) (chi K hij hjk ((H.obj k).obj x)))

theorem middleFaceComponentFormula_eq : appIso (middleFace H.toRawMap K hij hjk) x = middleFaceComponentFormula H K hij hjk x :=
  middleFace_component H K hij hjk x

def exchangeFaceComponentFormula :=
  whiskerLeftIso ((k0).map ha) ((α_ ((k0).map hb) kx ((t01).map ke12 ≫ tc)).symm ≪≫
      whiskerRightIso ((K.edge hij).hom.naturality he12) ((t01).map ke12 ≫ tc) ≪≫
      (α_ ka ((t01).map kh12) ((t01).map ke12 ≫ tc)))

theorem exchangeFaceComponentFormula_eq : appIso (exchangeFace H.toRawMap K hij hjk) x = exchangeFaceComponentFormula H K hij hjk x :=
  exchangeFace_component H K hij hjk x

def targetExpandedComponentFormula :=
  whiskerLeftIso ((k0).map ha ≫ ka) (whiskerRightIso ((t01).mapComp kh12 ke12) tc) ≪≫
      (α_ ((k0).map ha) ka (((t01).map kh12 ≫ (t01).map ke12) ≫ tc)) ≪≫
      whiskerLeftIso ((k0).map ha) (whiskerLeftIso ka (α_ ((t01).map kh12) ((t01).map ke12) tc))

theorem targetExpandedComponentFormula_eq : appIso (targetExpanded H.toRawMap K hij hjk) x = targetExpandedComponentFormula H K hij hjk x :=
  targetExpanded_component H K hij hjk x
end GlobalPairResolvedFaces

namespace GlobalPairResolvedSpine
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairEvaluation
open IndexedDiagram IndexedMap IndexedMapTriple IndexedMapComposition FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition GlobalPairAssembly
open GlobalPairResolvedFirstFace GlobalPairResolvedFaces
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k)

def spine := GlobalPairTriangle.firstFace H K hij hjk ≪≫ middleFace H.toRawMap K hij hjk ≪≫
    exchangeFace H.toRawMap K hij hjk ≪≫ (targetExpanded H.toRawMap K hij hjk).symm

def spineFormula := firstFaceComponentFormula H K hij hjk x ≪≫
  middleFaceComponentFormula H K hij hjk x ≪≫ exchangeFaceComponentFormula H K hij hjk x ≪≫
  (targetExpandedComponentFormula H K hij hjk x).symm

theorem spine_evaluation : appIso (spine H K hij hjk) x = spineFormula H K hij hjk x :=
  congrArg₂ Iso.trans (firstFaceComponentFormula_eq H K hij hjk x)
    (congrArg₂ Iso.trans (middleFaceComponentFormula_eq H K hij hjk x)
      (congrArg₂ Iso.trans (exchangeFaceComponentFormula_eq H K hij hjk x)
        (congrArg Iso.symm (targetExpandedComponentFormula_eq H K hij hjk x))))

theorem spineFormula_normalized : spineFormula H K hij hjk x =
    whiskerLeftIso ((K.obj i).map ((H.obj i).map ((F.comparison hij hjk).hom.app x)))
      (composeApp H.toRawMap K.toRawMap (lt_trans hij hjk) x) ≪≫
    PairCompositionComponent.normalizedPair H K hij hjk x := by
  apply Iso.ext
  dsimp only [spineFormula, firstFaceComponentFormula, middleFaceComponentFormula,
    exchangeFaceComponentFormula, targetExpandedComponentFormula,
    PairCompositionComponent.normalizedPair, mapSquare, chi, leftChi, triangleMap]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  bicategory

theorem spine_component : appIso (spine H K hij hjk) x =
    whiskerLeftIso ((K.obj i).map ((H.obj i).map ((F.comparison hij hjk).hom.app x)))
      (composeApp H.toRawMap K.toRawMap (lt_trans hij hjk) x) ≪≫
    PairCompositionComponent.normalizedPair H K hij hjk x :=
  (spine_evaluation H K hij hjk x).trans (spineFormula_normalized H K hij hjk x)
end GlobalPairResolvedSpine

namespace GlobalPairResolvedTarget
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairEvaluation GlobalPairResolvedEvaluation
open IndexedDiagram IndexedMap IndexedMapTriple IndexedMapComposition FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition GlobalPairAssembly
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k)
set_option quotPrecheck false
local notation "r12" => (F.restriction hjk)
local notation "r01" => (F.restriction hij)
local notation "s12" => (S.restriction hjk)
local notation "s01" => (S.restriction hij)
local notation "t01" => (T.restriction hij)
local notation "t12" => (T.restriction hjk)
local notation "h0" => (H.obj i)
local notation "h1" => (H.obj j)
local notation "h2" => (H.obj k)
local notation "k0" => (K.obj i)
local notation "k1" => (K.obj j)
local notation "k2" => (K.obj k)
local notation "q01" => (k0).map ((H.edge hij).hom.app ((r12).obj x)) ≫
  (K.edge hij).hom.app ((h1).obj ((r12).obj x))
local notation "tc" => (T.comparison hij hjk).hom.app ((k2).obj ((h2).obj x))

def firstNorm :
    rebase (GlobalPairClean.first (rawCompose H.toRawMap K.toRawMap) hij hjk)
      rfl (show ((r12).comp ((h1).comp k1)).comp t01 =
        ((r12).comp h1).comp ((k1).comp t01) by simp only [comp_assoc]) rfl rfl ≅
    tf H.toRawMap K hij hjk (nij H.toRawMap K hij) :=
  eqToIso (rebase_rebase _ _ _ _ _ _ _ _ _) ≪≫
    rebaseIso (comp_assoc r12 r01 ((h0).comp k0)).symm
      (show (r12).comp (((h1).comp k1).comp t01) =
        ((r12).comp h1).comp ((k1).comp t01) by simp only [comp_assoc]) rfl rfl
      ((pre r12).map₂Iso (edgeNormalization r01 s01 t01 h1 h0 k1 k0 (H.edge hij) (K.edge hij)))

def secondNorm :
    rebase (GlobalPairClean.second (rawCompose H.toRawMap K.toRawMap) hij hjk)
      (show ((r12).comp ((h1).comp k1)).comp t01 =
        ((r12).comp h1).comp ((k1).comp t01) by simp only [comp_assoc]) rfl rfl rfl ≅
    ts H.toRawMap K hij hjk (njk H.toRawMap K hjk) :=
  eqToIso (rebase_rebase _ _ _ _ _ _ _ _ _) ≪≫
    rebaseIso
      (show ((r12).comp ((h1).comp k1)).comp t01 =
        ((r12).comp h1).comp ((k1).comp t01) by simp only [comp_assoc])
      (comp_assoc ((h2).comp k2) t12 t01) rfl rfl
      ((post t01).map₂Iso (edgeNormalization r12 s12 t12 h2 h1 k2 k1 (H.edge hjk) (K.edge hjk)))

theorem firstNorm_component : appIso (firstNorm H K hij hjk) x =
    composeApp H.toRawMap K.toRawMap hij ((r12).obj x) := by
  unfold firstNorm
  apply eq_of_heq
  refine (GlobalTransportEvaluation.appIso_eqToIso_trans _ _ x).trans ?_
  refine (rebaseIso_app _ _ _ _ _ x).trans ?_
  exact heq_of_eq (RootTypedEdge.edge_component H.toRawMap K.toRawMap hij ((r12).obj x))

theorem secondNorm_component : appIso (secondNorm H K hij hjk) x =
    (t01).map₂Iso (composeApp H.toRawMap K.toRawMap hjk x) := by
  unfold secondNorm
  apply eq_of_heq
  refine (GlobalTransportEvaluation.appIso_eqToIso_trans _ _ x).trans ?_
  refine (rebaseIso_app _ _ _ _ _ x).trans ?_
  exact heq_of_eq (congrArg (t01).map₂Iso
    (RootTypedEdge.edge_component H.toRawMap K.toRawMap hjk x))

def shiftNorm := eqToIso (shift_triple
  (GlobalPairClean.first (rawCompose H.toRawMap K.toRawMap) hij hjk)
  (GlobalPairClean.second (rawCompose H.toRawMap K.toRawMap) hij hjk)
  (GlobalPairClean.third (rawCompose H.toRawMap K.toRawMap) hij hjk)
  (show ((r12).comp ((h1).comp k1)).comp t01 =
        ((r12).comp h1).comp ((k1).comp t01) by simp only [comp_assoc]) rfl)

theorem shiftNorm_component : appIso (shiftNorm H K hij hjk) x = Iso.refl _ :=
  eq_of_heq (eqToIso_app _ x)

theorem targetFace_component : appIso (targetFace H.toRawMap K hij hjk) x =
    appIso (GlobalPairClean.pastedNormalization (rawCompose H.toRawMap K.toRawMap) hij hjk) x ≪≫
    whiskerRightIso (composeApp H.toRawMap K.toRawMap hij ((r12).obj x))
      ((t01).map (((rawCompose H.toRawMap K.toRawMap).edge hjk).hom.app x) ≫ tc) ≪≫
    whiskerLeftIso q01 (whiskerRightIso
      ((t01).map₂Iso (composeApp H.toRawMap K.toRawMap hjk x)) tc) := by
  change appIso (GlobalPairClean.pastedNormalization (rawCompose H.toRawMap K.toRawMap) hij hjk ≪≫
    shiftNorm H K hij hjk ≪≫ whiskerRightIso (firstNorm H K hij hjk) _ ≪≫
    whiskerLeftIso _ (whiskerRightIso (secondNorm H K hij hjk) _)) x = _
  simp only [appIso_trans, appIso_whiskerLeft, appIso_whiskerRight]
  rw [shiftNorm_component, firstNorm_component, secondNorm_component]
  exact congrArg (fun q => appIso (GlobalPairClean.pastedNormalization
    (rawCompose H.toRawMap K.toRawMap) hij hjk) x ≪≫ q) (Iso.refl_trans _)
end GlobalPairResolvedTarget

namespace GlobalPairResolvedCorrection
open CategoryTheory Bicategory
variable {B : Type} [Bicategory.{0,0} B] {a b c d : B}
  {f f' : a ⟶ b} {g g' : b ⟶ c} (h : c ⟶ d)
  {p : a ⟶ d} (l : p ≅ f ≫ g ≫ h) (m : f ≅ f') (n : g ≅ g')

theorem correction :
    (l ≪≫ whiskerRightIso m (g ≫ h) ≪≫ whiskerLeftIso f' (whiskerRightIso n h)).symm ≪≫ l =
    whiskerRightIso m.symm (g' ≫ h) ≪≫ whiskerLeftIso f (whiskerRightIso n.symm h) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerRightIso_hom,
    whiskerRightIso_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact whisker_exchange m.inv (n.inv ▷ h)
end GlobalPairResolvedCorrection

namespace GlobalPairResolvedResult
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairEvaluation
open IndexedDiagram IndexedMap IndexedMapTriple IndexedMapComposition FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition GlobalPairAssembly
open GlobalPairResolvedSpine GlobalPairResolvedTarget
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k)

theorem globalPair_spine : globalPair H K hij hjk =
    spine H K hij hjk ≪≫ (targetFace H.toRawMap K hij hjk).symm := by
  simp only [globalPair, spine, Iso.trans_assoc]

theorem component : chi (composePairs H K) hij hjk x =
    PairCompositionComponent.component H K hij hjk x := by
  change appIso (globalPair H K hij hjk) x ≪≫
    leftPastedAppIso (triangleMap (composePairs H K) hij hjk) x = _
  erw [globalPair_spine, appIso_trans, appIso_symm, spine_component, targetFace_component]
  erw [GlobalPairResolvedClean.clean_component (composePairs H K) hij hjk x]
  simp only [PairCompositionComponent.component, Iso.trans_assoc]
  exact congrArg (fun q =>
    whiskerLeftIso ((K.obj i).map ((H.obj i).map ((F.comparison hij hjk).hom.app x)))
      (composeApp H.toRawMap K.toRawMap (lt_trans hij hjk) x) ≪≫
    PairCompositionComponent.normalizedPair H K hij hjk x ≪≫ q)
    (GlobalPairResolvedCorrection.correction
      ((T.comparison hij hjk).hom.app ((K.obj k).obj ((H.obj k).obj x)))
      (leftPastedAppIso (triangleMap (composePairs H K) hij hjk) x)
      (composeApp H.toRawMap K.toRawMap hij ((F.restriction hjk).obj x))
      ((T.restriction hij).map₂Iso (composeApp H.toRawMap K.toRawMap hjk x)))
end GlobalPairResolvedResult

end SquareKit.FiniteOverlap
