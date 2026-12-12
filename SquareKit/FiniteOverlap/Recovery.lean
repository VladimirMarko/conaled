import SquareKit.FiniteOverlap.Universal

/-! Identity maps and both composite recoveries on complete diagrams. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace IndexedIdentity
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedMap IndexedMapTriple
open FiniteHigherCell PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) {i j k l : I} (h : i < j) (q : j < k) (r : k < l)

def raw : RawMap F.toCore F.toCore where
  obj _ := Pseudofunctor.id _
  edge h := PointwiseInverse.equivalence
    (PseudofunctorCoherence.retarget (𝟙 _) ((comp_id (F.restriction h)).trans
      (id_comp (F.restriction h)).symm) rfl)
    (fun _ => Bicategory.Equivalence.id _) rfl

def middle := ConstantIndexedCone.rebase (F.comparison h q).hom
  (comp_id ((F.restriction q).comp (F.restriction h))).symm
  (id_comp (F.restriction (lt_trans h q))).symm rfl rfl

def first : FiniteHigherMap.leftDirect ((raw F).triangle h q) ≅ middle F h q :=
  Pseudofunctor.StrongTrans.isoMk (fun x => ρ_ ((F.comparison h q).hom.app x)) (by
    intro x y f
    dsimp +instances [middle, ConstantIndexedCone.rebase, FiniteHigherMap.leftDirect,
      RawMap.triangle, triangleDiagram, postTrans, raw, Pseudofunctor.id]
    simp only [PointwiseInverse.equivalence_hom]
    dsimp +instances [PseudofunctorCoherence.retarget]
    simp only [Category.id_comp, Category.comp_id]
    exact (ρ_ (F.comparison h q).hom).hom.as.naturality f)

def second : middle F h q ≅ GlobalPairClean.pasted (raw F) h q :=
  Pseudofunctor.StrongTrans.isoMk (fun x =>
    (λ_ ((F.comparison h q).hom.app x)).symm ≪≫ whiskerLeftIso (𝟙 _)
      ((λ_ _).symm ≪≫ whiskerRightIso ((F.restriction h).mapId ((F.restriction q).obj x)).symm _)) (by
    intro x y f
    exact ((λ_ (F.comparison h q).hom).symm ≪≫ whiskerLeftIso (𝟙 _)
      ((λ_ _).symm ≪≫ whiskerRightIso (postId (F.restriction h) (F.restriction q)).symm _)).hom.as.naturality f)

def pairs : PairData F.toCore F.toCore where
  toRawMap := raw F
  pair h q := first F h q ≪≫ second F h q ≪≫ (GlobalPairClean.pastedNormalization (raw F) h q).symm

theorem component (x : F.fiber k) :
    chi (pairs F) h q x = appIso (first F h q ≪≫ second F h q) x := by
  have e := GlobalPairResolvedClean.clean_component (pairs F) h q x
  change appIso ((pairs F).pair h q) x ≪≫ leftPastedAppIso (triangleMap (pairs F) h q) x = _
  rw [← e]
  exact IndexedCompletionUnit.appIso_cancel (first F h q) (second F h q)
    (GlobalPairClean.pastedNormalization (raw F) h q) x
end IndexedIdentity

namespace IndexedIdentity
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedMap IndexedMapTriple
open FiniteHigherCell PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans

variable {X Y : Type} [Bicategory.{0,0} X] [Bicategory.{0,0} Y]
  {a b c d : X} {i j : a ⟶ a} {m : b ⟶ b} {n : c ⟶ c}
  (u : i ≅ 𝟙 a) (v : j ≅ 𝟙 a) (w : m ≅ 𝟙 b) (z : n ≅ 𝟙 c)
  (f : a ⟶ b) (g : b ⟶ d) (s : a ⟶ c) (t : c ⟶ d)
  (A : f ≫ g ≅ s ≫ t)

def pad (f : a ⟶ b) := (λ_ f).symm ≪≫ whiskerRightIso u.symm f
def triangle (f : a ⟶ b) := (ρ_ f) ≪≫ (λ_ f).symm ≪≫ whiskerLeftIso (𝟙 _) (pad u f)
def pass (f : a ⟶ b) := whiskerLeftIso f w ≪≫ (ρ_ f) ≪≫ pad v f
def mapped (s : a ⟶ c) := whiskerLeftIso s z ≪≫ (ρ_ s) ≪≫ pad u s ≪≫ whiskerLeftIso i (pad v s)

def left : (f ≫ g) ≫ 𝟙 d ≅ 𝟙 a ≫ i ≫ j ≫ s ≫ t :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (triangle w g) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (triangle u f) _ ≪≫
  (α_ _ _ _) ≪≫ whiskerLeftIso _ ((α_ _ _ _) ≪≫ whiskerLeftIso _ (
    (α_ _ _ _).symm ≪≫ whiskerRightIso (pass v w f) _ ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso _ A))

def right : (f ≫ g) ≫ 𝟙 d ≅ 𝟙 a ≫ i ≫ j ≫ s ≫ t :=
  whiskerRightIso A _ ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso _ (triangle z t) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((ρ_ s) ≪≫ (λ_ s).symm) _ ≪≫
    (α_ _ _ _) ≪≫ whiskerLeftIso _ (
      (α_ _ _ _).symm ≪≫ whiskerRightIso (mapped u v z s) _ ≪≫
      (α_ _ _ _) ≪≫ whiskerLeftIso _ (α_ _ _ _))

theorem coherent : left u v w f g s t A = right u v z f g s t A := by
  apply Iso.ext
  dsimp +instances [left, right, triangle, mapped, pass, pad]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, associator_naturality_right_assoc]
  simp only [← whiskerLeft_comp]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp, associator_inv_naturality_middle_assoc]
  rw [← comp_whiskerRight_assoc (f ◁ w.inv), ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
    id_whiskerRight, Category.id_comp]
  simp only [whiskerLeft_comp]
  conv_rhs =>
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc]
  simp only [← whiskerLeft_comp]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc (s ◁ z.inv),
    ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp]
  simp only [whiskerLeft_comp]
  trans (ρ_ (f ≫ g)).hom ≫ (λ_ _).inv ≫ u.inv ▷ (f ≫ g) ≫ i ◁ (λ_ _).inv ≫
    i ◁ v.inv ▷ (f ≫ g) ≫ i ◁ j ◁ A.hom ≫ (λ_ _).inv
  · bicategory
  rw [← Category.assoc (i ◁ v.inv ▷ _), ← whiskerLeft_comp, ← whisker_exchange,
    whiskerLeft_comp, Category.assoc, ← Category.assoc (i ◁ (λ_ _).inv), ← whiskerLeft_comp,
    ← leftUnitor_inv_naturality, whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc]
  bicategory
end IndexedIdentity

namespace IndexedIdentity
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedMap IndexedMapTriple
open FiniteHigherCell PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans

variable {X Y : Type} [Bicategory.{0,0} X] [Bicategory.{0,0} Y]
  {a b c d : X} {i j : a ⟶ a} {m : b ⟶ b} {n : c ⟶ c}
  (u : i ≅ 𝟙 a) (v : j ≅ 𝟙 a) (w : m ≅ 𝟙 b) (z : n ≅ 𝟙 c)
  (f : a ⟶ b) (g : b ⟶ d) (s : a ⟶ c) (t : c ⟶ d)
  (A : f ≫ g ≅ s ≫ t)

theorem map_triangle (R : Pseudofunctor X Y) :
    mapSquare R (triangle u f) ≪≫ whiskerLeftIso _ (R.mapComp _ _) =
      mapped (R.mapId a) (R.map₂Iso u ≪≫ R.mapId a) (R.mapId b) (R.map f) := by
  apply Iso.ext
  dsimp +instances [mapSquare, triangle, mapped, pad]
  simp [R.map₂_iso_inv, Category.assoc]
  rw [← whisker_exchange (R.mapId a).inv, ← leftUnitor_inv_naturality_assoc,
    Iso.inv_hom_id_assoc, leftUnitor_inv_naturality_assoc (inv (R.map₂ u.hom) ▷ R.map f), whisker_exchange (R.mapId a).inv (inv (R.map₂ u.hom) ▷ R.map f)]
  rw [leftUnitor_inv_naturality_assoc ((R.mapId a).inv ▷ R.map f),
    whisker_exchange_assoc (R.mapId a).inv ((R.mapId a).inv ▷ R.map f)]
  bicategory

theorem id_square :
    mapSquare (Pseudofunctor.id X) A = A := by
  apply Iso.ext
  change 𝟙 _ ≫ A.hom ≫ 𝟙 _ = _
  simp
end IndexedIdentity

namespace IndexedIdentity
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedMap IndexedMapTriple
open FiniteHigherCell PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] (F : Diagram I) {i j k l : I} (h : i < j) (q : j < k) (r : k < l)

theorem nat {X Y : Type} [Bicategory.{0,0} X] [Bicategory.{0,0} Y]
    {P Q : Pseudofunctor X Y} (a : P ⟶ Q) (x : X) :
    (a.naturality (𝟙 x)).symm = pass (P.mapId x) (Q.mapId x) (a.app x) := by
  apply Iso.ext
  simp [pass, pad, Pseudofunctor.StrongTrans.naturality_id_inv]

theorem triple (x : F.fiber l) : Compatible (pairs F) h q r x := by
  let A := TripleComponent.component _ _ _ _ _ _ _ _ _ _ (F.associativity h q r) x
  let u := (F.restriction h).mapId ((F.restriction q).obj ((F.restriction r).obj x))
  let v := ((F.restriction q).comp (F.restriction h)).mapId ((F.restriction r).obj x)
  let w := (F.restriction (lt_trans h q)).mapId ((F.restriction r).obj x)
  let z := (F.restriction h).mapId ((F.restriction (lt_trans q r)).obj x)
  have N := nat (F.comparison h q).hom ((F.restriction r).obj x)
  have M : mappedPair (pairs F) h q r x =
      mapped u v z ((F.restriction h).map ((F.comparison q r).hom.app x)) := by
    unfold mappedPair
    rw [component]
    exact map_triangle ((F.restriction q).mapId ((F.restriction r).obj x))
      ((F.comparison q r).hom.app x) (F.restriction h)
  have P : sourceComparison (pairs F) h q r x = whiskerRightIso A (𝟙 _) :=
    congrArg (fun m => whiskerRightIso m (𝟙 _)) (id_square _ _ _ _ A)
  unfold Compatible leftExpansion targetComparison rightExpansion
  rw [P, M, component, component, component]
  erw [N]
  rw [Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc]
  exact coherent u v w z _ _ _ _ A

def identity : IndexedMapTriple.Map F F where
  toPairData := pairs F
  triple := triple F
end IndexedIdentity

namespace AtomicMapping
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence Precompose IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} [DecidableEq α] {S T : Diagram (Finset α)}
  (hT : IndexedCompletionUnit.Effective T)
  {H K J : IndexedMapTriple.Map S T}
  {i j k : Finset α} (h : i < j) (q : j < k)
open IndexedCompletionUnit StrictPre

open IndexedIdentity DescentLocalInverse
/-- Recover the identity on the complete input from the actual composite. -/
def unitLeftRecovery : Bicategory.Equivalence
    (IndexedSquare.compose (IndexedCompletionUnit.unit T) (inverseMap T hT)) (identity T) :=
  recover hT (fun p => DescentLocalInverse.recovery T hT {p})

/-- Recover the identity on the completion in the opposite order. -/
def unitRightRecovery : Bicategory.Equivalence
    (IndexedSquare.compose (inverseMap T hT) (IndexedCompletionUnit.unit T)) (identity (completion T)) :=
  recover (completion_effective T) (fun p => counit T hT {p})
end AtomicMapping

end SquareKit.FiniteOverlap
