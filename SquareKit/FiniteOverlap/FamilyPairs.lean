import SquareKit.FiniteOverlap.PairTransport

/-! Pointwise maps of products and their comparison modifications. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace AtomicFamily
open CategoryTheory Bicategory SquareKit IndexedMap IndexedMapTriple IndexedProduct
open AtomicIndexedDiagram FiniteHigherCell PseudofunctorMapping PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
variable {α : Type} {B D : α → Type} [∀ p, Bicategory.{0,0} (B p)] [∀ p, Bicategory.{0,0} (D p)]
  (L : ∀ p, Pseudofunctor (B p) (D p)) {i j k l : Finset α} (h : i < j) (q : j < k) (r : k < l)

def obj (i : Finset α) : Pseudofunctor (Fiber B i) (Fiber D i) :=
  assemble (fun p : i => D p.val)
    (fun p => (evaluation (fun a : i => B a.val) p).toPseudofunctor.comp (L p.val))

theorem commute :
    (restriction B h).comp (obj L i) = (obj L j).comp (restriction D h) := by
  apply PseudofunctorCoherence.ext
    (F := (restriction B h).comp (obj L i)) (G := (obj L j).comp (restriction D h)) rfl
  · apply heq_of_eq
    funext x
    apply Iso.ext
    funext p
    dsimp +instances [Pseudofunctor.comp, restriction, obj, assemble, IndexedProduct.evaluation, reindex, IndexedProduct.bicategory, IndexedProduct.categoryStruct]
    simp
  · apply heq_of_eq
    funext x y z f g
    apply Iso.ext
    funext p
    dsimp +instances [Pseudofunctor.comp, restriction, obj, assemble, IndexedProduct.evaluation, reindex, IndexedProduct.bicategory, IndexedProduct.categoryStruct]
    simp

def raw : RawMap (diagram B).toCore (diagram D).toCore where
  obj := obj L
  edge h := PointwiseInverse.equivalence
    (PseudofunctorCoherence.retarget (𝟙 _) (commute L h) rfl)
    (fun _ => Bicategory.Equivalence.id _) rfl

theorem edge_app (x : Fiber B j) :
    ((raw L).edge h).hom.app x = 𝟙 ((obj L i).obj ((restriction B h).obj x)) := rfl

theorem edge_nat {x y : Fiber B j} (f : x ⟶ y) :
    ((raw L).edge h).hom.naturality f =
      (ρ_ ((obj L i).map ((restriction B h).map f))) ≪≫
      (λ_ ((obj L i).map ((restriction B h).map f))).symm := rfl
end AtomicFamily

namespace AtomicFamily
open CategoryTheory Bicategory SquareKit IndexedMap IndexedMapTriple IndexedProduct
open AtomicIndexedDiagram FiniteHigherCell PseudofunctorMapping PseudofunctorPostcomposition
open scoped Pseudofunctor.StrongTrans
variable {α : Type} {B D : α → Type} [∀ p, Bicategory.{0,0} (B p)] [∀ p, Bicategory.{0,0} (D p)]
  (L : ∀ p, Pseudofunctor (B p) (D p)) {i j k l : Finset α} (h : i < j) (q : j < k) (r : k < l)

def middle : ((restriction B q).comp (restriction B h)).comp (obj L i) ⟶ (obj L k).comp (restriction D (lt_trans h q)) := ConstantIndexedCone.rebase
  (𝟙 ((restriction B (lt_trans h q)).comp (obj L i)))
  (congrArg (fun R => R.comp (obj L i)) (restriction_comp B h q).symm)
  (commute L (lt_trans h q)) rfl rfl

def first : FiniteHigherMap.leftDirect ((raw L).triangle h q) ≅ middle L h q :=
  Pseudofunctor.StrongTrans.isoMk (fun x =>
    whiskerRightIso ((obj L i).mapId ((restriction B (lt_trans h q)).obj x)) (𝟙 _) ≪≫ (λ_ _)) (by
      intro x y f
      exact (whiskerRightIso (postId (obj L i) (restriction B (lt_trans h q))) (𝟙 _) ≪≫
        (λ_ _)).hom.as.naturality f)

def second : middle L h q ≅ GlobalPairClean.pasted (raw L) h q :=
  Pseudofunctor.StrongTrans.isoMk (fun x =>
    (λ_ (𝟙 ((obj L i).obj ((restriction B (lt_trans h q)).obj x)))).symm ≪≫
      whiskerLeftIso (𝟙 _) (ρ_ _).symm) (by
      intro x y f
      dsimp +instances [middle, GlobalPairClean.pasted, GlobalPairClean.first, GlobalPairClean.second,
        GlobalPairClean.third, ConstantIndexedCone.rebase, preTrans, postTrans, diagram, core]
      simp only [edge_app, edge_nat, comparison_app, comparison_naturality]
      funext p
      dsimp +instances [restriction, reindex, IndexedProduct.bicategory, IndexedProduct.categoryStruct]
      simp only [Category.id_comp, Category.comp_id]
      bicategory)

def pairs : PairData (diagram B).toCore (diagram D).toCore where
  toRawMap := raw L
  pair h q := first L h q ≪≫ second L h q ≪≫ (GlobalPairClean.pastedNormalization (raw L) h q).symm
end AtomicFamily

end SquareKit.FiniteOverlap
