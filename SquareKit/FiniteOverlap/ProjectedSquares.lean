import SquareKit.FiniteOverlap.Propagation

/-! Constructing compatible restriction squares by local equivalence. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace FamilyRestriction
open CategoryTheory Bicategory SquareKit HigherCategory IndexedProduct IndexedProductMapping
open PseudofunctorMapping PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
variable {I A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  {C : I → Type} [∀ i, Bicategory.{0,0} (C i)]
  (R : ∀ i, Pseudofunctor B (C i)) (F G : Pseudofunctor A B)

def family : (F ⟶ G) ⥤ (∀ i, F.comp (R i) ⟶ G.comp (R i)) where
  obj a i := postTrans (R i) a
  map m i := postMod (R i) m
  map_id a := funext (fun i => (postHom (R i) F G).map_id a)
  map_comp m n := funext (fun i => (postHom (R i) F G).map_comp m n)

def pack (a : ∀ i, F.comp (R i) ⟶ G.comp (R i)) :
    F.comp (assemble C R) ⟶ G.comp (assemble C R) :=
  GlobalPair.rebase (assembleTrans C a) (comp_assemble C F R).symm (comp_assemble C G R).symm rfl rfl

def unpack {a : F ⟶ G} {b : ∀ i, F.comp (R i) ⟶ G.comp (R i)}
    (e : postTrans (assemble C R) a ≅ pack R F G b) :
    (family R F G).obj a ≅ b :=
  Pi.isoMk (fun i => Pseudofunctor.StrongTrans.isoMk
    (fun x => (Pi.eval _ i).mapIso (FiniteHigherCell.appIso e x))
    (fun f => congrFun (e.hom.as.naturality f) i))

variable [∀ x y, ((assemble C R).mapFunctor x y).IsEquivalence]
instance ess : (family R F G).EssSurj where
  mem_essImage b := by
    let f := postHom (assemble C R) F G
    exact ⟨f.objPreimage (pack R F G b), ⟨unpack R F G (f.objObjPreimageIso _)⟩⟩
end FamilyRestriction

namespace FamilyRestriction
open CategoryTheory Bicategory SquareKit HigherCategory IndexedProduct IndexedProductMapping
open PseudofunctorMapping PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
variable {I A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  {C : I → Type} [∀ i, Bicategory.{0,0} (C i)]
  (R : ∀ i, Pseudofunctor B (C i)) (F G : Pseudofunctor A B)
variable [∀ x y, ((assemble C R).mapFunctor x y).IsEquivalence]

def packCell {a b : F ⟶ G} (m : (family R F G).obj a ⟶ (family R F G).obj b) :
    postTrans (assemble C R) a ⟶ postTrans (assemble C R) b where
  as.app x i := (m i).as.app x
  as.naturality f := funext (fun i => (m i).as.naturality f)

instance full : (family R F G).Full where
  map_surjective {a b} m := by
    let f := postHom (assemble C R) F G
    refine ⟨f.preimage (packCell R F G m), ?_⟩
    funext i
    ext x
    exact congrArg (fun t => t.as.app x i) (f.map_preimage (packCell R F G m))

instance faithful : (family R F G).Faithful where
  map_injective {a b} {m n} e := by
    apply (postHom (assemble C R) F G).map_injective
    ext x
    funext i
    exact congrArg (fun t => t.as.app x) (congrFun e i)

instance equiv : (family R F G).IsEquivalence := {}
end FamilyRestriction

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {X : Type} [Bicategory.{0,0} X]
  {a b c d e f g h : X} {p : a ⟶ b} {q : b ⟶ d} {r : a ⟶ c} {s : c ⟶ d}
  {p' : e ⟶ f} {q' : f ⟶ h} {r' : e ⟶ g} {s' : g ⟶ h}
  {u : a ⟶ e} {v : b ⟶ f} {w : c ⟶ g} {z : d ⟶ h}
  (A : p ≫ v ≅ u ≫ p') (B : q ≫ z ≅ v ≫ q')
  (C : r ≫ w ≅ u ≫ r') (D : s ≫ z ≅ w ≫ s')
  (M : p ≫ q ≅ r ≫ s) (N : p' ≫ q' ≅ r' ≫ s')

def face (e : Bicategory.Equivalence g h) (he : e.hom = s') : r ≫ w ≅ u ≫ r' :=
  PairCancellation.cancelRight e he
    ((stackSquare M D).symm ≪≫ whiskerLeftIso p B ≪≫ stackSquare A N)

theorem face_cube (e : Bicategory.Equivalence g h) (he : e.hom = s') :
    Cube A B (face A B D M N e he) D M N := by
  have w := PairCancellation.cancelRight_spec e he
    ((stackSquare M D).symm ≪≫ whiskerLeftIso p B ≪≫ stackSquare A N)
  unfold Cube face
  apply Iso.ext
  dsimp [adjustSquare]
  have k := congrArg Iso.hom w
  rw [whiskerRightIso_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom] at k
  rw [k]
  simp
end SquareCoherence
namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {B C : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (F : Pseudofunctor B C)
  {a₀ a₁ a₂ b₀ b₁ b₂ : B}
  {h₁ : a₀ ⟶ a₁} {h₂ : a₁ ⟶ a₂} {k₁ : b₀ ⟶ b₁} {k₂ : b₁ ⟶ b₂}
  {u : a₀ ⟶ b₀} {v : a₁ ⟶ b₁} {w : a₂ ⟶ b₂}
  (q₁ : h₁ ≫ v ≅ u ≫ k₁) (q₂ : h₂ ≫ w ≅ v ≫ k₂)

def unpaste (e : Bicategory.Equivalence a₀ a₁) (he : e.hom = h₁)
    (m : (h₁ ≫ h₂) ≫ w ≅ u ≫ (k₁ ≫ k₂)) : h₂ ≫ w ≅ v ≫ k₂ := by
  subst h₁
  exact (HomWhiskering.left e.hom b₂).preimageIso
    ((α_ _ _ _).symm ≪≫ m ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso q₁.symm _ ≪≫ (α_ _ _ _))

theorem unpaste_spec (e : Bicategory.Equivalence a₀ a₁) (he : e.hom = h₁)
    (m : (h₁ ≫ h₂) ≫ w ≅ u ≫ (k₁ ≫ k₂)) :
    pasteSquare q₁ (unpaste q₁ e he m) = m := by
  subst h₁
  apply Iso.ext
  have a : e.hom ◁ (unpaste q₁ e rfl m).hom =
      ((α_ _ _ _).symm ≪≫ m ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso q₁.symm k₂ ≪≫ (α_ _ _ _)).hom :=
    (HomWhiskering.left e.hom b₂).map_preimage _
  dsimp [pasteSquare]
  rw [a]
  simp [Category.assoc]
end SquareCoherence

namespace Precompose
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : Diagram I}
  (P : IndexedMapTriple.Map F S)
  {H K J : IndexedMapTriple.Map S T}
  (b : ∀ i, H.obj i ⟶ K.obj i)
  {i j k : I} (h : i < j) (q : j < k)

open PseudofunctorComposition GlobalPair PairCancellation
set_option quotPrecheck false
local notation "R" => ((S.restriction q).comp (S.restriction h))
local notation "U" => ((T.restriction q).comp (T.restriction h))
variable (d : (H.edge (lt_trans h q)).hom ≫ postTrans (T.restriction (lt_trans h q)) (b k) ≅
    preTrans (S.restriction (lt_trans h q)) (b i) ≫ (K.edge (lt_trans h q)).hom)
  (p : (H.edge h).hom ≫ postTrans (T.restriction h) (b j) ≅
    preTrans (S.restriction h) (b i) ≫ (K.edge h).hom)
def faceSquare : edgePath H.toPairData h q ≫ postTrans U (b k) ≅
    preTrans R (b i) ≫ edgePath K.toPairData h q :=
  face (Interchanger.exchange (S.comparison h q).hom (b i)) d
    (Interchanger.exchange (b k) (T.comparison h q).hom).symm
    (modPair H.toPairData h q) (modPair K.toPairData h q)
    (Biequivalence.mapEquivalence (pre (K.obj k)) (T.comparison h q)) rfl

theorem face_law (x : S.fiber k) :
    Cube ((b i).naturality ((S.comparison h q).hom.app x)) (appIso d x)
      (appIso (faceSquare b h q d) x)
      ((T.comparison h q).hom.naturality ((b k).app x)).symm
      (pair H.toPairData h q x) (pair K.toPairData h q x) := by
  rw [← app_modPair, ← app_modPair]
  have w := face_cube (Interchanger.exchange (S.comparison h q).hom (b i)) d
    (Interchanger.exchange (b k) (T.comparison h q).hom).symm
    (modPair H.toPairData h q) (modPair K.toPairData h q)
    (Biequivalence.mapEquivalence (pre (K.obj k)) (T.comparison h q)) rfl
  apply (cube_iff _ _ _ _ _ _).mpr
  exact congrArg (fun t => t.as.app x) ((cube_iff _ _ _ _ _ _).mp w)
end Precompose

namespace Precompose
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : Diagram I}
  (P : IndexedMapTriple.Map F S)
  {H K J : IndexedMapTriple.Map S T}
  (b : ∀ i, H.obj i ⟶ K.obj i)
  {i j k : I} (h : i < j) (q : j < k)

open PseudofunctorComposition GlobalPair PairCancellation
set_option quotPrecheck false
local notation "R" => ((S.restriction q).comp (S.restriction h))
local notation "U" => ((T.restriction q).comp (T.restriction h))
variable (d : (H.edge (lt_trans h q)).hom ≫ postTrans (T.restriction (lt_trans h q)) (b k) ≅
    preTrans (S.restriction (lt_trans h q)) (b i) ≫ (K.edge (lt_trans h q)).hom)
  (p : (H.edge h).hom ≫ postTrans (T.restriction h) (b j) ≅
    preTrans (S.restriction h) (b i) ≫ (K.edge h).hom)
local notation "fst" => GlobalPairClean.first
local notation "snd" => GlobalPairClean.second

def prefixSquare : fst H.toRawMap h q ≫
    postTrans (T.restriction h) (preTrans (S.restriction q) (b j)) ≅
    preTrans R (b i) ≫ fst K.toRawMap h q :=
  Pseudofunctor.StrongTrans.isoMk (fun x => appIso p ((S.restriction q).obj x))
    (fun f => p.hom.as.naturality ((S.restriction q).map f))

def remainderSquare : snd H.toRawMap h q ≫ postTrans U (b k) ≅
    postTrans (T.restriction h) (preTrans (S.restriction q) (b j)) ≫ snd K.toRawMap h q :=
  unpaste (prefixSquare b h q p)
    (moveEquivalence (comp_assoc _ _ _).symm (comp_assoc _ _ _).symm rfl rfl
      (Biequivalence.mapEquivalence (pre (S.restriction q)) (H.edge h)))
    (move_hom _ _ _ _ _) (faceSquare b h q d)

theorem paste_remainder (x : S.fiber k) :
    pasteSquare (appIso p ((S.restriction q).obj x)) (appIso (remainderSquare b h q d p) x) =
      appIso (faceSquare b h q d) x := by
  have w : pasteSquare (prefixSquare b h q p) (remainderSquare b h q d p) = faceSquare b h q d :=
    unpaste_spec _ _ _ _
  exact congrArg (fun t => appIso t x) w
end Precompose

namespace Precompose
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : Diagram I}
  (P : IndexedMapTriple.Map F S)
  {H K J : IndexedMapTriple.Map S T}
  (b : ∀ i, H.obj i ⟶ K.obj i)
  {i j k : I} (h : i < j) (q : j < k)

open PseudofunctorComposition GlobalPair PairCancellation
set_option quotPrecheck false
local notation "R" => ((S.restriction q).comp (S.restriction h))
local notation "U" => ((T.restriction q).comp (T.restriction h))
variable (d : (H.edge (lt_trans h q)).hom ≫ postTrans (T.restriction (lt_trans h q)) (b k) ≅
    preTrans (S.restriction (lt_trans h q)) (b i) ≫ (K.edge (lt_trans h q)).hom)
  (p : (H.edge h).hom ≫ postTrans (T.restriction h) (b j) ≅
    preTrans (S.restriction h) (b i) ≫ (K.edge h).hom)
local notation "endpt" => (comp_assoc (K.obj k) (T.restriction q) (T.restriction h))
local notation "top" => ((H.edge q).hom ≫ postTrans (T.restriction q) (b k))
local notation "bot" => (preTrans (S.restriction q) (b j) ≫ (K.edge q).hom)

def down : rebase (postTrans (T.restriction h) top) rfl endpt rfl rfl ≅
    GlobalPairClean.second H.toRawMap h q ≫ postTrans U (b k) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun x => (T.restriction h).mapComp ((H.edge q).hom.app x)
      ((T.restriction q).map ((b k).app x))) (by
    intro x y f
    dsimp +instances [rebase, ConstantIndexedCone.rebase, GlobalPairClean.second, postTrans,
      Pseudofunctor.comp]
    simp [Category.assoc, (T.restriction h).map₂_iso_inv])

def up : rebase (postTrans (T.restriction h) bot) rfl endpt rfl rfl ≅
    postTrans (T.restriction h) (preTrans (S.restriction q) (b j)) ≫ GlobalPairClean.second K.toRawMap h q :=
  Pseudofunctor.StrongTrans.isoMk
    (fun x => (T.restriction h).mapComp ((b j).app ((S.restriction q).obj x))
      ((K.edge q).hom.app x)) (by
    intro x y f
    exact ((post (T.restriction h)).mapComp (preTrans (S.restriction q) (b j))
      (K.edge q).hom).hom.as.naturality f)

def projected : postTrans (T.restriction h) top ≅ postTrans (T.restriction h) bot :=
  undo rfl endpt rfl rfl
    (down b h q ≪≫ remainderSquare b h q d p ≪≫ (up b h q).symm)
end Precompose

namespace Precompose
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : Diagram I}
  (P : IndexedMapTriple.Map F S)
  {H K J : IndexedMapTriple.Map S T}
  (b : ∀ i, H.obj i ⟶ K.obj i)
  {i j k : I} (h : i < j) (q : j < k)

open PseudofunctorComposition GlobalPair PairCancellation
set_option quotPrecheck false
local notation "R" => ((S.restriction q).comp (S.restriction h))
local notation "U" => ((T.restriction q).comp (T.restriction h))
variable (d : (H.edge (lt_trans h q)).hom ≫ postTrans (T.restriction (lt_trans h q)) (b k) ≅
    preTrans (S.restriction (lt_trans h q)) (b i) ≫ (K.edge (lt_trans h q)).hom)
  (p : (H.edge h).hom ≫ postTrans (T.restriction h) (b j) ≅
    preTrans (S.restriction h) (b i) ≫ (K.edge h).hom)
local notation "endpt" => (comp_assoc (K.obj k) (T.restriction q) (T.restriction h))
local notation "top" => ((H.edge q).hom ≫ postTrans (T.restriction q) (b k))
local notation "bot" => (preTrans (S.restriction q) (b j) ≫ (K.edge q).hom)

theorem projected_law (a : top ≅ bot) (ha : (post (T.restriction h)).map₂Iso a =
    projected b h q d p) (x : S.fiber k) :
    mapSquare (T.restriction h) (appIso a x) = appIso (remainderSquare b h q d p) x := by
  have w := eq_of_heq (GlobalPairResolvedEvaluation.rebaseIso_app rfl endpt rfl rfl
    ((post (T.restriction h)).map₂Iso a) x)
  rw [ha] at w
  conv at w => rhs; rw [← ha]
  unfold projected at w
  rw [redo] at w
  apply Iso.ext
  dsimp [mapSquare]
  have u := congrArg Iso.hom w.symm
  change (T.restriction h).map₂ (appIso a x).hom =
      ((T.restriction h).mapComp _ _).hom ≫ (appIso (remainderSquare b h q d p) x).hom ≫
        ((T.restriction h).mapComp _ _).inv at u
  rw [u]
  simp
  exact Iso.inv_hom_id_assoc _ _
end Precompose

end SquareKit.FiniteOverlap
