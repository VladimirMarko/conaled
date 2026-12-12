import SquareKit.FiniteOverlap.CompositionSquares

/-! Pasting a second compatible comparison. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d e f g h i j k l : B}
  {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f} {s : g ⟶ h} {t : i ⟶ j} {r' : k ⟶ l}
  {u : a ⟶ c} {v : b ⟶ d} {w : c ⟶ e} {x : d ⟶ f}
  {y : e ⟶ g} {z : f ⟶ h} {m : g ⟶ i} {n : h ⟶ j}
  {w' : c ⟶ k} {x' : d ⟶ l} {y' : k ⟶ g} {z' : l ⟶ h}
  (A : p ≫ v ≅ u ≫ q) (C : q ≫ x ≅ w ≫ r)
  (D : r ≫ z ≅ y ≫ s) (E : s ≫ n ≅ m ≫ t)
  (G : q ≫ x' ≅ w' ≫ r') (H : r' ≫ z' ≅ y' ≫ s)

def across {u' : a ⟶ c} {w' : c ⟶ e} (l : u' ≅ u) (r : w' ≅ w) :
    u' ≫ w' ≅ u ≫ w := whiskerRightIso l _ ≪≫ whiskerLeftIso _ r

theorem stack_adjust {u₀ : a ⟶ c} {v₀ : b ⟶ d} {w₀ : c ⟶ e} {x₀ : d ⟶ f}
    (L : u₀ ≅ u) (R : v₀ ≅ v) (M : w₀ ≅ w) (N : x₀ ≅ x) :
    stackSquare (adjustSquare A L R) (adjustSquare C M N) =
      adjustSquare (stackSquare A C) (across L M) (across R N) := by
  apply Iso.ext
  dsimp [adjustSquare, stackSquare, across]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← associator_naturality_right_assoc, ← whisker_exchange_assoc A.hom N.hom]
  bicategory
end SquareCoherence

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d e f g h i j k l : B}
  {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f} {s : g ⟶ h} {t : i ⟶ j} {r' : k ⟶ l}
  {u : a ⟶ c} {v : b ⟶ d} {w : c ⟶ e} {x : d ⟶ f}
  {y : e ⟶ g} {z : f ⟶ h} {m : g ⟶ i} {n : h ⟶ j}
  {w' : c ⟶ k} {x' : d ⟶ l} {y' : k ⟶ g} {z' : l ⟶ h}
  (A : p ≫ v ≅ u ≫ q) (C : q ≫ x ≅ w ≫ r)
  (D : r ≫ z ≅ y ≫ s) (E : s ≫ n ≅ m ≫ t)
  (G : q ≫ x' ≅ w' ≫ r') (H : r' ≫ z' ≅ y' ≫ s)

def nest (u : a ⟶ c) (w : c ⟶ e) (y : e ⟶ g) (m : g ⟶ i) :
    (u ≫ w) ≫ (y ≫ m) ≅ u ≫ (w ≫ y) ≫ m :=
  (α_ _ _ _) ≪≫ whiskerLeftIso _ (α_ _ _ _).symm

theorem stack_nest :
    stackSquare (stackSquare A C) (stackSquare D E) =
      adjustSquare (stackSquare A (stackSquare (stackSquare C D) E))
        (nest u w y m) (nest v x z n) := by
  apply Iso.ext
  dsimp [stackSquare, adjustSquare, nest]
  bicategory

theorem adj_refl : adjustSquare A (Iso.refl _) (Iso.refl _) = A := by
  apply Iso.ext
  simp [adjustSquare]

theorem stack_swap (L : w ≫ y ≅ w' ≫ y') (R : x ≫ z ≅ x' ≫ z')
    (mid : stackSquare C D = adjustSquare (stackSquare G H) L R) :
    stackSquare (stackSquare A C) (stackSquare D E) =
      adjustSquare (stackSquare (stackSquare A G) (stackSquare H E))
        (exchange u m L) (exchange v n R) := by
  rw [stack_nest, mid, stack_nest A G H]
  rw [← adj_refl E, stack_adjust, ← adj_refl A, stack_adjust, adj_refl A, adj_refl E,
    adjustSquare_trans, adjustSquare_trans]
  congr 1 <;> apply Iso.ext <;> dsimp [across, nest, exchange] <;> bicategory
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

variable {P Q : Pseudofunctor B C} (η : P ⟶ Q)

theorem stack_nat : stackSquare (η.naturality h₁) (mapSquare Q q₁) =
    adjustSquare (stackSquare (mapSquare P q₁) (η.naturality k₁))
      (η.naturality u).symm (η.naturality v).symm := by
  have n := η.naturality_naturality q₁.hom
  apply Iso.ext
  dsimp [stackSquare, adjustSquare, mapSquare]
  simp [η.naturality_comp_hom, Category.assoc] at n
  have e := congrArg (fun w => P.map h₁ ◁ (η.naturality v).inv ≫
    (α_ _ _ _).inv ≫ (P.mapComp h₁ v).inv ▷ η.app b₁ ≫ w ≫
    η.app a₀ ◁ (Q.mapComp u k₁).hom ≫ (α_ _ _ _).inv) n.symm
  simpa [Category.assoc, -inv_whiskerLeft] using e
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

variable {D : Type} [Bicategory.{0,0} D] (G : Pseudofunctor C D)
theorem map_comp : mapSquare (F.comp G) q₁ = mapSquare G (mapSquare F q₁) := by
  apply Iso.ext
  dsimp [mapSquare, Pseudofunctor.comp]
  simp [Category.assoc]

theorem map_adjust_stack {c₀ c₁ : B} {l : c₀ ⟶ c₁} {s : b₀ ⟶ c₀} {t : b₁ ⟶ c₁}
    (r : k₁ ≫ t ≅ s ≫ l) {m : a₀ ⟶ c₀} {n : a₁ ⟶ c₁}
    (L : m ≅ u ≫ s) (R : n ≅ v ≫ t) :
    mapSquare F (adjustSquare (stackSquare q₁ r) L R) =
      adjustSquare (stackSquare (mapSquare F q₁) (mapSquare F r))
        (F.map₂Iso L ≪≫ F.mapComp _ _) (F.map₂Iso R ≪≫ F.mapComp _ _) := by
  rw [mapSquare_adjustSquare, mapSquare_stackSquare]
  apply Iso.ext
  dsimp [adjustSquare]
  simp [Category.assoc]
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

theorem change_nat {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
    {P Q : Pseudofunctor A B} {a b : P ⟶ Q} (M : a ≅ b) {x y : A} (f : x ⟶ y) :
    a.naturality f = adjustSquare (b.naturality f) (appIso M x) (appIso M y) := by
  apply Iso.ext
  dsimp [adjustSquare, appIso]
  rw [← Category.assoc, M.hom.as.naturality, Category.assoc, ← comp_whiskerRight]
  have w : M.hom.as.app x ≫ M.inv.as.app x = 𝟙 _ := (appIso M x).hom_inv_id
  rw [w, id_whiskerRight, Category.comp_id]

theorem edge_nat {a b : F.fiber j} (f : a ⟶ b) :
    ((HK).edge h).hom.naturality f =
    adjustSquare (liftSquare (K.obj i) ((H.edge h).hom.naturality f)
      ((K.edge h).hom.naturality ((H.obj j).map f)))
      (composeApp H.toRawMap K.toRawMap h a) (composeApp H.toRawMap K.toRawMap h b) := by
  rw [← RootTypedEdge.edge_component, ← RootTypedEdge.edge_component]
  exact change_nat (edgeNormalization (F.restriction h) (S.restriction h) (T.restriction h)
    (H.obj j) (H.obj i) (K.obj j) (K.obj i) (H.edge h) (K.edge h)) f
end IndexedSquare

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d e f g h i j k l : B}
  {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f} {s : g ⟶ h} {t : i ⟶ j} {r' : k ⟶ l}
  {u : a ⟶ c} {v : b ⟶ d} {w : c ⟶ e} {x : d ⟶ f}
  {y : e ⟶ g} {z : f ⟶ h} {m : g ⟶ i} {n : h ⟶ j}
  {w' : c ⟶ k} {x' : d ⟶ l} {y' : k ⟶ g} {z' : l ⟶ h}
  (A : p ≫ v ≅ u ≫ q) (C : q ≫ x ≅ w ≫ r)
  (D : r ≫ z ≅ y ≫ s) (E : s ≫ n ≅ m ≫ t)
  (G : q ≫ x' ≅ w' ≫ r') (H : r' ≫ z' ≅ y' ≫ s)
theorem swap_total (L : w' ≫ y' ≅ w ≫ y) (R : x' ≫ z' ≅ x ≫ z)
    (mid : stackSquare C D = adjustSquare (stackSquare G H) L.symm R.symm)
    {U : a ⟶ e} {V : b ⟶ f} {Y : e ⟶ i} {Z : f ⟶ j}
    {U' : a ⟶ k} {V' : b ⟶ l} {Y' : e ⟶ i} {Z' : f ⟶ j}
    (a' : U ≅ u ≫ w) (b' : V ≅ v ≫ x) (c' : Y ≅ Y') (d' : Z ≅ Z')
    (J : U' ≅ u ≫ w') (K : V' ≅ v ≫ x') (M : Y' ≅ y ≫ m) (N : Z' ≅ z ≫ n) :
    stackSquare (adjustSquare (stackSquare A C) a' b')
        (adjustSquare (stackSquare D E) (c' ≪≫ M) (d' ≪≫ N)) =
      adjustSquare (stackSquare (adjustSquare (stackSquare A G) J K) (stackSquare H E))
        (across a' c' ≪≫ (separate u m L J M).symm)
        (across b' d' ≪≫ (separate v n R K N).symm) := by
  rw [stack_adjust, stack_swap A C D E G H _ _ mid]
  conv => rhs; rw [← adj_refl (stackSquare H E), stack_adjust]
  rw [adjustSquare_trans, adjustSquare_trans]
  congr 1 <;> apply Iso.ext <;> dsimp [across, separate, exchange] <;>
    simp only [Category.assoc, whiskerLeft_comp] <;>
    simp only [whiskerLeft_id, Category.comp_id, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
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
def joinTriple := joinPath H K h ((F.restriction q).obj ((F.restriction r).obj x))
  ((H.edge q).hom.app ((F.restriction r).obj x) ≫ (S.restriction q).map ((H.edge r).hom.app x))
  ((K.edge q).hom.app ((S.restriction r).obj ((H.obj l).obj x)) ≫
    (T.restriction q).map ((K.edge r).hom.app ((H.obj l).obj x))) (joinPair H K q r x)

theorem second_comp :
    second HK h q r x =
      adjustSquare (liftSquare (K.obj i) (second H h q r x) (second K h q r ((H.obj l).obj x)))
        (joinTriple H K h q r x) (joinPair H K h (lt_trans q r) x) := by
  unfold second
  rw [edge_nat, pair_comp]
  unfold liftSquare
  rw [map_adjust_stack, mapSquare_stackSquare]
  have n := stack_nat (pair H q r x) (K.edge h).hom
  rw [map_comp, map_comp] at n
  refine (swap_total _ _ _ _ _ _ _ _ n _ _ _ _ ((K.obj i).mapComp _ _) ((K.obj i).mapComp _ _) _ _).trans ?_
  unfold joinTriple joinPair joinPath across
  simp only [Iso.trans_assoc]
  rfl
end IndexedSquare

end SquareKit.FiniteOverlap
