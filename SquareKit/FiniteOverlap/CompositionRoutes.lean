import SquareKit.FiniteOverlap.CompositionGrid

/-! Compatibility of the two routes through the pasting grid. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {B C : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (F : Pseudofunctor B C)
  {a b c d e f : B} {u : a ⟶ b} {v : b ⟶ c} {w : c ⟶ d}
  {s : b ⟶ e} {t : e ⟶ d} {z : d ⟶ f}
  {N : v ≫ w ≅ s ≫ t}

theorem Rel.vert {x y x' y' x'' y'' : a ⟶ b}
    {l : x ≅ y} {m : x' ≅ y'} {n : x'' ≅ y''}
    {i : x ≅ x'} {j : y ≅ y'} {k : x' ≅ x''} {p : y' ≅ y''}
    (h : Rel l m i j) (q : Rel m n k p) : Rel l n (i ≪≫ k) (j ≪≫ p) := by
  unfold Rel at *
  rw [← Iso.trans_assoc, h, Iso.trans_assoc, q, Iso.trans_assoc]

theorem join_base {X : a ⟶ c} {Y Y₀ : e ⟶ f} {U₀ : a ⟶ e}
    (A : U₀ ≅ u ≫ s) (C : Y₀ ≅ Y) (N : v ≫ w ≅ s ≫ t) (J : X ≅ u ≫ v) (L : Y ≅ t ≫ z) :
    Rel (across A C ≪≫ (separate u z N J L).symm)
      (exchange u z N.symm)
      (across A (C ≪≫ L)) (across J (Iso.refl _)) := by
  have r : Rel N N (across (Iso.refl v) (Iso.refl w)) (across (Iso.refl s) (Iso.refl t)) := by
    simp [Rel]
  simpa using join_rel A C J L r (Iso.refl _) (Iso.refl _)

theorem join_mapped {X : a ⟶ c} {Y Y₀ : e ⟶ f} {U₀ : a ⟶ e}
    (A : U₀ ≅ u ≫ s) (C : Y₀ ≅ Y) (N : v ≫ w ≅ s ≫ t) (J : X ≅ u ≫ v) (L : Y ≅ t ≫ z) :
    Rel (F.map₂Iso (across A C ≪≫ (separate u z N J L).symm))
      (exchange (F.map u) (F.map z) (mapSquare F N).symm)
      (F.mapComp _ _ ≪≫ across (F.map₂Iso A ≪≫ F.mapComp _ _)
        (F.map₂Iso C ≪≫ F.map₂Iso L ≪≫ F.mapComp _ _))
      (F.mapComp _ _ ≪≫ across (F.map₂Iso J ≪≫ F.mapComp _ _) (F.mapComp _ _)) := by
  have p := (Rel.map F _ (join_base A C N J L)).vert (exchange_map F N u z)
  simp only [← Iso.trans_assoc, across_map] at p
  simpa [across_trans, Iso.trans_assoc] using p
end ExchangeGrid

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : F.fiber l)
open IndexedMapComposition GlobalPairAssembly GlobalPair
set_option quotPrecheck false
local notation "HK" => (composePairs H K)
open ExchangeGrid
local notation "y" => ((F.restriction r).obj x)
local notation "u" => ((S.restriction r).obj ((H.obj l).obj x))
local notation "f" => ((H.edge r).hom.app x)
local notation "g" => ((K.edge r).hom.app ((H.obj l).obj x))
local notation "a₁" => (composeApp H.toRawMap K.toRawMap h ((F.restriction q).obj y))
local notation "a₂" => (composeApp H.toRawMap K.toRawMap q y)
local notation "a₃" => (composeApp H.toRawMap K.toRawMap r x)
local notation "T₁" => (T.restriction h)
local notation "T₂" => (T.restriction q)
local notation "T₃" => ((T₂).comp T₁)
local notation "e₂" => ((H.edge q).hom.app y)
local notation "d₂" => ((K.edge q).hom.app u)
local notation "I₀" => ((K.edge h).hom.naturality e₂)
local notation "K₀" => ((K.edge h).hom.naturality ((S.restriction q).map f))
local notation "J₀" => (mapSquare T₁ ((K.edge q).hom.naturality f))
local notation "X₁" => ((K.obj i).map ((H.edge h).hom.app ((F.restriction q).obj y)))
local notation "X₂" => ((K.obj i).map ((S.restriction h).map e₂))
local notation "X₃" => ((K.obj i).map ((S.restriction h).map ((S.restriction q).map f)))
local notation "Y₁" => ((K.edge h).hom.app ((S.restriction q).obj u))
local notation "Y₂" => ((T₁).map d₂)
local notation "Y₃" => ((T₃).map g)
theorem rel_pair :
    Rel (joinPair H K h q y) (exchange X₁ ((T₁).map ((K.edge q).hom.app ((H.obj k).obj y))) (I₀).symm)
      (across a₁ ((T₁).map₂Iso a₂ ≪≫ (T₁).mapComp _ _))
      (across ((K.obj i).mapComp _ _) (Iso.refl _)) := by
  unfold joinPair joinPath
  rw [← Iso.trans_assoc]
  exact join_base _ _ _ _ _

theorem rel_tail :
    Rel ((T₁).map₂Iso (joinPair H K q r x))
      (exchange ((T₁).map ((K.obj j).map e₂)) Y₃ (J₀).symm)
      ((T₁).mapComp _ _ ≪≫ across ((T₁).map₂Iso a₂ ≪≫ (T₁).mapComp _ _)
        ((T₃).map₂Iso a₃ ≪≫ (T₃).mapComp _ _))
      ((T₁).mapComp _ _ ≪≫ across (((K.obj j).comp T₁).mapComp _ _) ((T₁).mapComp _ _)) := by
  unfold joinPair joinPath
  rw [← Iso.trans_assoc]
  exact join_mapped _ _ _ _ _ _
end IndexedSquare

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {B C : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (F : Pseudofunctor B C)
  {a b c d e f : B} {u : a ⟶ b} {v : b ⟶ c} {w : c ⟶ d}
  {s : b ⟶ e} {t : e ⟶ d} {z : d ⟶ f}
  {N : v ≫ w ≅ s ≫ t}
theorem join_flat {X : a ⟶ c} {Y Y₀ : e ⟶ f} {U₀ : a ⟶ e}
    (A : U₀ ≅ u ≫ s) (C : Y₀ ≅ Y) (N : v ≫ w ≅ s ≫ t) (J : X ≅ u ≫ v) (L : Y ≅ t ≫ z)
    {u' : a ⟶ b} {V : a ⟶ e} (U : u ≅ u') (i : U₀ ≅ V) (B : V ≅ u' ≫ s)
    (r : Rel A B i (across U (Iso.refl _))) :
    Rel (across A C ≪≫ (separate u z N J L).symm)
      (whiskerRightIso B _ ≪≫ exchange u' z N.symm)
      (across i (C ≪≫ L)) (across (J ≪≫ across U (Iso.refl _)) (Iso.refl _)) := by
  have n : Rel N N (across (Iso.refl v) (Iso.refl w)) (across (Iso.refl s) (Iso.refl t)) := by
    simp [Rel]
  have e := join_rel (Iso.refl _) C J L n U (Iso.refl _)
  simp only [across_id, Iso.trans_refl, Iso.refl_trans] at e
  have h := (r.right (C ≪≫ L)).trans e
  unfold Rel at *
  rw [refl_across] at h
  simpa only [Iso.trans_assoc, across] using h
end ExchangeGrid

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : F.fiber l)
open IndexedMapComposition GlobalPairAssembly GlobalPair
set_option quotPrecheck false
local notation "HK" => (composePairs H K)
open ExchangeGrid
local notation "y" => ((F.restriction r).obj x)
local notation "u" => ((S.restriction r).obj ((H.obj l).obj x))
local notation "f" => ((H.edge r).hom.app x)
local notation "g" => ((K.edge r).hom.app ((H.obj l).obj x))
local notation "a₁" => (composeApp H.toRawMap K.toRawMap h ((F.restriction q).obj y))
local notation "a₂" => (composeApp H.toRawMap K.toRawMap q y)
local notation "a₃" => (composeApp H.toRawMap K.toRawMap r x)
local notation "T₁" => (T.restriction h)
local notation "T₂" => (T.restriction q)
local notation "T₃" => ((T₂).comp T₁)
local notation "e₂" => ((H.edge q).hom.app y)
local notation "d₂" => ((K.edge q).hom.app u)
local notation "I₀" => ((K.edge h).hom.naturality e₂)
local notation "K₀" => ((K.edge h).hom.naturality ((S.restriction q).map f))
local notation "J₀" => (mapSquare T₁ ((K.edge q).hom.naturality f))
local notation "X₁" => ((K.obj i).map ((H.edge h).hom.app ((F.restriction q).obj y)))
local notation "X₂" => ((K.obj i).map ((S.restriction h).map e₂))
local notation "X₃" => ((K.obj i).map ((S.restriction h).map ((S.restriction q).map f)))
local notation "Y₁" => ((K.edge h).hom.app ((S.restriction q).obj u))
local notation "Y₂" => ((T₁).map d₂)
local notation "Y₀" => ((T₁).map ((K.edge q).hom.app ((H.obj k).obj y)))
local notation "Y₃" => ((T₃).map g)
theorem rel_flat :
    Rel (flatJoin H K h q r x)
      (whiskerRightIso (exchange X₁ Y₀ (I₀).symm) _ ≪≫
        exchange (X₁ ≫ X₂) Y₃ (stackSquare K₀ J₀).symm)
      (across (across a₁ ((T₁).map₂Iso a₂ ≪≫ (T₁).mapComp _ _))
        ((T₃).map₂Iso a₃ ≪≫ (T₃).mapComp _ _))
      (across ((K.obj i).mapComp _ _ ≪≫ across ((K.obj i).mapComp _ _) (Iso.refl _))
        (Iso.refl _)) := by
  let A := (K.obj i).mapComp ((H.edge h).hom.app ((F.restriction q).obj y))
    ((S.restriction h).map e₂)
  have n : (edgePath K h q).naturality f = stackSquare K₀ J₀ := by
    apply Iso.ext
    rfl
  unfold flatJoin
  erw [n]
  exact join_flat _ _ _ _ _ A _ _ (rel_pair H K h q r x)
end IndexedSquare

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {B C : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (F : Pseudofunctor B C)
  {a b c d e f : B} {u : a ⟶ b} {v : b ⟶ c} {w : c ⟶ d}
  {s : b ⟶ e} {t : e ⟶ d} {z : d ⟶ f}
  {N : v ≫ w ≅ s ≫ t}

theorem join_long {X : a ⟶ c} {Y Y₀ : e ⟶ f} {U₀ : a ⟶ e}
    (A : U₀ ≅ u ≫ s) (C : Y₀ ≅ Y) (J : X ≅ u ≫ v) (L : Y ≅ t ≫ z)
    {v' : b ⟶ c} {t' : e ⟶ d} {z' : d ⟶ f} {N' : v' ≫ w ≅ s ≫ t'}
    {V : v ≅ v'} {T : t ≅ t'} (Z : z ≅ z')
    (r : Rel N N' (across V (Iso.refl _)) (across (Iso.refl _) T))
    {Y' : e ⟶ f} {i : Y₀ ≅ Y'} {l : Y' ≅ t' ≫ z'}
    (p : Rel C l i (L ≪≫ across T Z)) :
    Rel (across A C ≪≫ (separate u z N J L).symm)
      (whiskerLeftIso _ l ≪≫ exchange u z' N'.symm)
      (across A i) (across (J ≪≫ across (Iso.refl _) V) (across (Iso.refl _) Z)) := by
  have e := join_rel (Iso.refl _) (Iso.refl _) J L r (Iso.refl _) Z
  simp only [across_id, Iso.refl_trans] at e
  unfold Rel at *
  rw [Iso.trans_assoc, e, ← Iso.trans_assoc, across_trans, Iso.trans_refl, p,
    ← Iso.trans_assoc, ← refl_across l, across_trans, Iso.trans_refl]
end ExchangeGrid

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : F.fiber l)
open IndexedMapComposition GlobalPairAssembly GlobalPair
set_option quotPrecheck false
local notation "HK" => (composePairs H K)
open ExchangeGrid
local notation "y" => ((F.restriction r).obj x)
local notation "u" => ((S.restriction r).obj ((H.obj l).obj x))
local notation "f" => ((H.edge r).hom.app x)
local notation "g" => ((K.edge r).hom.app ((H.obj l).obj x))
local notation "a₁" => (composeApp H.toRawMap K.toRawMap h ((F.restriction q).obj y))
local notation "a₂" => (composeApp H.toRawMap K.toRawMap q y)
local notation "a₃" => (composeApp H.toRawMap K.toRawMap r x)
local notation "T₁" => (T.restriction h)
local notation "T₂" => (T.restriction q)
local notation "T₃" => ((T₂).comp T₁)
local notation "e₂" => ((H.edge q).hom.app y)
local notation "d₂" => ((K.edge q).hom.app u)
local notation "I₀" => ((K.edge h).hom.naturality e₂)
local notation "K₀" => ((K.edge h).hom.naturality ((S.restriction q).map f))
local notation "J₀" => (mapSquare T₁ ((K.edge q).hom.naturality f))
local notation "X₁" => ((K.obj i).map ((H.edge h).hom.app ((F.restriction q).obj y)))
local notation "X₂" => ((K.obj i).map ((S.restriction h).map e₂))
local notation "X₃" => ((K.obj i).map ((S.restriction h).map ((S.restriction q).map f)))
local notation "Y₁" => ((K.edge h).hom.app ((S.restriction q).obj u))
local notation "Y₂" => ((T₁).map d₂)
local notation "Y₀" => ((T₁).map ((K.edge q).hom.app ((H.obj k).obj y)))
local notation "Y₃" => ((T₃).map g)
local notation "D₁" => ((K.obj i).mapComp ((H.edge h).hom.app ((F.restriction q).obj y))
  ((S.restriction h).map (e₂ ≫ (S.restriction q).map f)))
local notation "D₂" => (((S.restriction h).comp (K.obj i)).mapComp e₂ ((S.restriction q).map f))
local notation "D₃" => ((T₁).mapComp d₂ ((T₂).map g))
local notation "init" => (across a₁ ((T₁).mapComp _ _ ≪≫
  across ((T₁).map₂Iso a₂ ≪≫ (T₁).mapComp _ _) ((T₃).map₂Iso a₃ ≪≫ (T₃).mapComp _ _)))
local notation "final" => (across ((K.obj i).mapComp _ _ ≪≫ across ((K.obj i).mapComp _ _) (Iso.refl _))
        (Iso.refl _))

theorem rel_long :
    Rel (joinTriple H K h q r x)
      (whiskerLeftIso _ (exchange ((T₁).map ((K.obj j).map e₂)) Y₃ (J₀).symm) ≪≫
        exchange X₁ (Y₂ ≫ Y₃) (pasteSquare I₀ K₀).symm)
      init (across (D₁ ≪≫ across (Iso.refl _) D₂) (across (Iso.refl _) D₃)) := by
  unfold joinTriple joinPath
  rw [← Iso.trans_assoc]
  exact join_long _ _ _ _ D₃ (nat_rel (K.edge h).hom e₂ ((S.restriction q).map f))
    (rel_tail H K h q r x)
end IndexedSquare

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : F.fiber l)
open IndexedMapComposition GlobalPairAssembly GlobalPair
set_option quotPrecheck false
local notation "HK" => (composePairs H K)
open ExchangeGrid
local notation "y" => ((F.restriction r).obj x)
local notation "u" => ((S.restriction r).obj ((H.obj l).obj x))
local notation "f" => ((H.edge r).hom.app x)
local notation "g" => ((K.edge r).hom.app ((H.obj l).obj x))
local notation "a₁" => (composeApp H.toRawMap K.toRawMap h ((F.restriction q).obj y))
local notation "a₂" => (composeApp H.toRawMap K.toRawMap q y)
local notation "a₃" => (composeApp H.toRawMap K.toRawMap r x)
local notation "T₁" => (T.restriction h)
local notation "T₂" => (T.restriction q)
local notation "T₃" => ((T₂).comp T₁)
local notation "e₂" => ((H.edge q).hom.app y)
local notation "d₂" => ((K.edge q).hom.app u)
local notation "I₀" => ((K.edge h).hom.naturality e₂)
local notation "K₀" => ((K.edge h).hom.naturality ((S.restriction q).map f))
local notation "J₀" => (mapSquare T₁ ((K.edge q).hom.naturality f))
local notation "X₁" => ((K.obj i).map ((H.edge h).hom.app ((F.restriction q).obj y)))
local notation "X₂" => ((K.obj i).map ((S.restriction h).map e₂))
local notation "X₃" => ((K.obj i).map ((S.restriction h).map ((S.restriction q).map f)))
local notation "Y₁" => ((K.edge h).hom.app ((S.restriction q).obj u))
local notation "Y₂" => ((T₁).map d₂)
local notation "Y₀" => ((T₁).map ((K.edge q).hom.app ((H.obj k).obj y)))
local notation "Y₃" => ((T₃).map g)
local notation "D₁" => ((K.obj i).mapComp ((H.edge h).hom.app ((F.restriction q).obj y))
  ((S.restriction h).map (e₂ ≫ (S.restriction q).map f)))
local notation "D₂" => (((S.restriction h).comp (K.obj i)).mapComp e₂ ((S.restriction q).map f))
local notation "D₃" => ((T₁).mapComp d₂ ((T₂).map g))
local notation "init" => (across a₁ ((T₁).mapComp _ _ ≪≫
  across ((T₁).map₂Iso a₂ ≪≫ (T₁).mapComp _ _) ((T₃).map₂Iso a₃ ≪≫ (T₃).mapComp _ _)))
local notation "final" => (across ((K.obj i).mapComp _ _ ≪≫ across ((K.obj i).mapComp _ _) (Iso.refl _))
        (Iso.refl _))

theorem compare :
    expand HK h q r x ≪≫ flatJoin H K h q r x =
      joinTriple H K h q r x ≪≫ across ((K.obj i).map₂Iso (expand H h q r x))
        (expand K h q r ((H.obj l).obj x)) := by
  have left := (expand_rel ((T₁).mapComp (((HK).edge q).hom.app y)
    ((T₂).map (((HK).edge r).hom.app x))) a₁
      ((T₁).map₂Iso a₂ ≪≫ (T₁).mapComp _ _) ((T₃).map₂Iso a₃ ≪≫ (T₃).mapComp _ _)).trans
        (rel_flat H K h q r x)
  have top := mapped_expand (K.obj i)
    ((S.restriction h).mapComp e₂ ((S.restriction q).map f))
    ((H.edge h).hom.app ((F.restriction q).obj y))
  have bot : Rel (expand K h q r ((H.obj l).obj x)) (α_ Y₁ Y₂ Y₃).symm
      (across (Iso.refl _) D₃) (Iso.refl _) := by
    unfold ExchangeGrid.Rel expand TripleSquare.flatten
    rw [refl_across, Iso.trans_refl]
    rfl
  have right := (rel_long H K h q r x).trans (top.mul bot)
  unfold ExchangeGrid.Rel at left right
  erw [grid X₁ Y₃ I₀ K₀ J₀] at left
  have aux {A : Type} [Category A] {a b c : A} (l r : a ≅ b) (t : b ≅ c)
      (e : l ≪≫ t = r ≪≫ t) : l = r := by simpa [Iso.ext_iff] using e
  rw [Iso.trans_assoc (whiskerLeftIso _ _)] at right
  exact aux _ _ _ (left.trans right.symm)
end IndexedSquare

namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : F.fiber l)
open IndexedMapComposition GlobalPairAssembly GlobalPair
set_option quotPrecheck false
local notation "HK" => (composePairs H K)

theorem first_eq :
    first H h q r x = adjustSquare (rawFirst H h q r x) (expand H h q r x) (Iso.refl _) := rfl

theorem first_comp :
    first HK h q r x =
      adjustSquare (liftSquare (K.obj i) (first H h q r x) (first K h q r ((H.obj l).obj x)))
        (joinTriple H K h q r x) (joinPair H K (lt_trans h q) r x) := by
  rw [first_eq, first_eq, first_eq, rawFirst_comp]
  unfold liftSquare
  rw [mapSquare_adjustSquare, stack_adjust, adjustSquare_trans, adjustSquare_trans, compare]
  simp only [Iso.refl_trans]
  have a : (K.obj i).map₂Iso (Iso.refl ((H.edge (lt_trans h q)).hom.app
      ((F.restriction r).obj x) ≫ (S.restriction (lt_trans h q)).map ((H.edge r).hom.app x))) =
      Iso.refl _ := by apply Iso.ext; simp
  erw [a, ExchangeGrid.across_id, Iso.trans_refl]
  rfl
end IndexedSquare

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {B C : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (F : Pseudofunctor B C)
  {a₀ a₁ a₂ b₀ b₁ b₂ : B}
  {h₁ : a₀ ⟶ a₁} {h₂ : a₁ ⟶ a₂} {k₁ : b₀ ⟶ b₁} {k₂ : b₁ ⟶ b₂}
  {u : a₀ ⟶ b₀} {v : a₁ ⟶ b₁} {w : a₂ ⟶ b₂}
  (q₁ : h₁ ≫ v ≅ u ≫ k₁) (q₂ : h₂ ≫ w ≅ v ≫ k₂)

variable {c₀ c₁ c₂ : C}
  {l₁ : c₀ ⟶ c₁} {l₂ : c₁ ⟶ c₂}
  {s : F.obj b₀ ⟶ c₀} {t : F.obj b₁ ⟶ c₁} {z : F.obj b₂ ⟶ c₂}
  (r₁ : F.map k₁ ≫ t ≅ s ≫ l₁) (r₂ : F.map k₂ ≫ z ≅ t ≫ l₂)

variable {A : Type} [Bicategory.{0,0} A] (G : Pseudofunctor A B)
  {x y z' : A} {f : x ⟶ y} {g : y ⟶ z'}
  {a : G.obj x ⟶ b₀} {b : G.obj y ⟶ b₁} {c : G.obj z' ⟶ b₂}
  (p₁ : G.map f ≫ b ≅ a ≫ k₁) (p₂ : G.map g ≫ c ≅ b ≫ k₂)

theorem route_adjust {a' : G.obj x ⟶ b₀} {b' : G.obj y ⟶ b₁} {c' : G.obj z' ⟶ b₂}
    (L : a' ≅ a) (M : b' ≅ b) (R : c' ≅ c) :
    route G (adjustSquare p₁ L M) (adjustSquare p₂ M R) =
      adjustSquare (route G p₁ p₂) L R := by
  unfold route
  rw [pasteSquare_adjustSquare]
  apply Iso.ext
  dsimp [adjustSquare]
  simp only [Category.assoc, whisker_exchange_assoc]

theorem route_comp {a' : F.obj (G.obj x) ⟶ c₀} {b' : F.obj (G.obj y) ⟶ c₁}
    {c' : F.obj (G.obj z') ⟶ c₂}
    (L : a' ≅ F.map a ≫ s) (M : b' ≅ F.map b ≫ t) (R : c' ≅ F.map c ≫ z) :
    route (G.comp F) (adjustSquare (liftSquare F p₁ r₁) L M)
      (adjustSquare (liftSquare F p₂ r₂) M R) =
    adjustSquare (liftSquare F (route G p₁ p₂) (route F r₁ r₂)) L R := by
  rw [route_adjust, lift_route]
end SquareCoherence
namespace IndexedSquare
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram
open IndexedMap IndexedMapTriple FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T)
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : F.fiber l)
open IndexedMapComposition GlobalPairAssembly GlobalPair
set_option quotPrecheck false
local notation "HK" => (composePairs H K)

theorem left_comp :
    left HK h q r x =
      adjustSquare (liftSquare (K.obj i) (left H h q r x) (left K h q r ((H.obj l).obj x)))
        (joinTriple H K h q r x) (composeApp H.toRawMap K.toRawMap (lt_trans h (lt_trans q r)) x) := by
  unfold left
  rw [first_comp, pair_comp]
  exact route_comp _ _ _ _ _ _ _ _ _

theorem right_comp :
    right HK h q r x =
      adjustSquare (liftSquare (K.obj i) (right H h q r x) (right K h q r ((H.obj l).obj x)))
        (joinTriple H K h q r x) (composeApp H.toRawMap K.toRawMap (lt_trans h (lt_trans q r)) x) := by
  unfold right
  rw [second_comp, pair_comp]
  exact route_comp _ _ _ _ _ _ _ _ _

end IndexedSquare

end SquareKit.FiniteOverlap
