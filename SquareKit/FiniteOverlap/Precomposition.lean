import SquareKit.FiniteOverlap.Cubes

/-! Unit precomposition on transformations and modifications. -/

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
variable {B C : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (F : Pseudofunctor B C)
  {a₀ a₁ a₂ b₀ b₁ b₂ : B}
  {h₁ : a₀ ⟶ a₁} {h₂ : a₁ ⟶ a₂} {k₁ : b₀ ⟶ b₁} {k₂ : b₁ ⟶ b₂}
  {u : a₀ ⟶ b₀} {v : a₁ ⟶ b₁} {w : a₂ ⟶ b₂}
  (q₁ : h₁ ≫ v ≅ u ≫ k₁) (q₂ : h₂ ≫ w ≅ v ≫ k₂)

theorem map_flip : (mapSquare F q₁).symm = mapSquare F q₁.symm := by
  apply Iso.ext
  simp [mapSquare]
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
  (a : IndexedMapping.ArrowCore H K)
  {i j k : I} (h : i < j) (q : j < k)

variable (x : F.fiber k)
theorem pre_path :
    pathSquare (preCore P a) h q x =
      along (a.obj i) (pathSquare a h q ((P.obj k).obj x))
        (joinPair P.toPairData H.toPairData h q x) (joinPair P.toPairData K.toPairData h q x) := by
  unfold pathSquare
  rw [pre_component, pre_component]
  suffices w : (pasteSquare (edgeComponent P a h ((F.restriction q).obj x))
      (mapSquare (T.restriction h) (edgeComponent P a q x))).symm =
      (along (a.obj i) (pathSquare a h q ((P.obj k).obj x))
        (joinPair P.toPairData H.toPairData h q x) (joinPair P.toPairData K.toPairData h q x)).symm from
    congrArg Iso.symm w
  unfold edgeComponent along SquareCoherence.change pathSquare
  simp only [paste_symm, Iso.symm_symm_eq]
  erw [map_flip, map_flip (T.restriction h) (appIso (a.edge q) _)]
  simp only [Iso.symm_symm_eq, map_adjust_stack]
  rw [naturality_symm_comp]
  have n := SquareCoherence.transpose _ _ _ _ _ _
    (edge_cube a h ((P.edge q).hom.app x))
  rw [map_flip] at n
  refine (swap_total _ _ _ _ _ _ _ _ n _ _ _ _ ((H.obj i).mapComp _ _) ((K.obj i).mapComp _ _) _ _).trans ?_
  unfold joinPair joinPath across
  simp only [Iso.trans_assoc]
  rfl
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
  (a : IndexedMapping.ArrowCore H K)
  {i j k : I} (h : i < j) (q : j < k)

variable (b : IndexedMapping.Arrow H K)
theorem pre_law (x : F.fiber k) :
    PairLaw (preCore P b.toArrowCore) h q x := by
  unfold PairLaw
  rw [pre_path, pre_component]
  have w := cube_lift (b.obj i) (pair P.toPairData h q x) _ _ _ _ _
    (joinPair P.toPairData H.toPairData h q x) (composeApp P.toRawMap H.toRawMap (lt_trans h q) x)
    (joinPair P.toPairData K.toPairData h q x) (composeApp P.toRawMap K.toRawMap (lt_trans h q) x)
    (law h q b ((P.obj k).obj x))
  erw [← pair_comp, ← pair_comp] at w
  exact w

def preArrow : IndexedMapping.Arrow (compose P H) (compose P K) where
  toArrowCore := preCore P b.toArrowCore
  pair h q x := (pair_cube_iff _ _ _ _ _ _ _).mp (pre_law P h q b x)
end Precompose

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {B C : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (F : Pseudofunctor B C)
  {a₀ a₁ a₂ b₀ b₁ b₂ : B}
  {h₁ : a₀ ⟶ a₁} {h₂ : a₁ ⟶ a₂} {k₁ : b₀ ⟶ b₁} {k₂ : b₁ ⟶ b₂}
  {u : a₀ ⟶ b₀} {v : a₁ ⟶ b₁} {w : a₂ ⟶ b₂}
  (q₁ : h₁ ≫ v ≅ u ≫ k₁) (q₂ : h₂ ≫ w ≅ v ≫ k₂)

variable {u' : a₀ ⟶ b₀} {v' : a₁ ⟶ b₁} {w' : a₂ ⟶ b₂}
  (r₁ : h₁ ≫ v' ≅ u' ≫ k₁) (r₂ : h₂ ≫ w' ≅ v' ≫ k₂)
  (l : u ⟶ u') (m : v ⟶ v') (n : w ⟶ w')
theorem paste_cell
    (a : q₁.hom ≫ l ▷ k₁ = h₁ ◁ m ≫ r₁.hom)
    (b : q₂.hom ≫ m ▷ k₂ = h₂ ◁ n ≫ r₂.hom) :
    (pasteSquare q₁ q₂).hom ≫ l ▷ (k₁ ≫ k₂) =
      (h₁ ≫ h₂) ◁ n ≫ (pasteSquare r₁ r₂).hom := by
  dsimp [pasteSquare]
  simp only [Category.assoc, comp_whiskerLeft, Iso.inv_hom_id_assoc]
  rw [← associator_naturality_left, ← Category.assoc (q₁.hom ▷ _),
    ← comp_whiskerRight, a, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    b, whiskerLeft_comp_assoc]

theorem change_cell {h : a₀ ⟶ a₁} {k : b₀ ⟶ b₁} (L : h ≅ h₁) (R : k ≅ k₁)
    (a : q₁.hom ≫ l ▷ k₁ = h₁ ◁ m ≫ r₁.hom) :
    (change q₁ L R).hom ≫ l ▷ k = h ◁ m ≫ (change r₁ L R).hom := by
  dsimp [change, adjustSquare]
  simp only [Category.assoc]
  rw [whisker_exchange, ← Category.assoc q₁.hom, a, Category.assoc, whisker_exchange_assoc]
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
  {a b : IndexedMapping.Arrow H K}
  {i j k : I} (h : i < j) (q : j < k)

theorem edge_cell (m : IndexedMapping.Cell a b) (x : S.fiber j) :
    (appIso (a.edge h) x).hom ≫ (m.obj i).as.app ((S.restriction h).obj x) ▷ (K.edge h).hom.app x =
      (H.edge h).hom.app x ◁ (T.restriction h).map₂ ((m.obj j).as.app x) ≫ (appIso (b.edge h) x).hom :=
  congrArg (fun t => t.as.app x) (m.edge h)

theorem pre_cell_law (m : IndexedMapping.Cell a b) (x : F.fiber j) :
    (edgeComponent P a.toArrowCore h x).hom ≫
      (m.obj i).as.app ((P.obj i).obj ((F.restriction h).obj x)) ▷ ((compose P K).edge h).hom.app x =
    ((compose P H).edge h).hom.app x ◁ (T.restriction h).map₂
      ((m.obj j).as.app ((P.obj j).obj x)) ≫ (edgeComponent P b.toArrowCore h x).hom :=
  change_cell _ _ _ _ _ _
    (paste_cell _ _ _ _ _ _ _ ((m.obj i).as.naturality ((P.edge h).hom.app x)).symm
      (edge_cell h m ((P.obj j).obj x)))

def preCell (m : IndexedMapping.Cell a b) :
    IndexedMapping.Cell (preArrow P a) (preArrow P b) where
  obj i := preMod (P.obj i) (m.obj i)
  edge h := by
    ext x
    exact pre_cell_law P h m x
end Precompose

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

theorem stack_flip : (stackSquare A C).symm = pasteSquare A.symm C.symm := by
  apply Iso.ext
  simp [stackSquare, pasteSquare]

theorem change_stack {p' : a ⟶ b} {q' : c ⟶ d} {r' : e ⟶ f}
    (L : p' ≅ p) (M : q' ≅ q) (R : r' ≅ r) :
    stackSquare (change A L M) (change C M R) = change (stackSquare A C) L R := by
  unfold change
  rw [stack_flip, ← pasteSquare_adjustSquare _ _ L M R]
  apply Iso.ext
  simp [stackSquare, pasteSquare]

theorem change_adjust {p' : a ⟶ b} {q' : c ⟶ d} {u' : a ⟶ c} {v' : b ⟶ d}
    (L : p' ≅ p) (R : q' ≅ q) (U : u' ≅ u) (V : v' ≅ v) :
    change (adjustSquare A U V) L R = adjustSquare (change A L R) U V := by
  apply Iso.ext
  dsimp [change, adjustSquare]
  simp only [Category.assoc, whisker_exchange_assoc, whisker_exchange]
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
  (a : IndexedMapping.ArrowCore H K)
  {i j k : I} (h : i < j) (q : j < k)

variable (b : IndexedMapping.Arrow H K) (c : IndexedMapping.Arrow K J)

theorem edge_comp (x : S.fiber j) :
    appIso ((IndexedMapping.arrowComp b c).edge h) x =
      adjustSquare (stackSquare (appIso (b.edge h) x) (appIso (c.edge h) x))
        (Iso.refl _) ((T.restriction h).mapComp _ _) := by
  apply Iso.ext
  simp [appIso, IndexedMapping.arrowComp, IndexedMapping.arrowCoreComp, composeSquare,
    pre, post, postComp, adjustSquare, stackSquare, preTrans, Category.assoc]

theorem pre_edge_comp (x : F.fiber j) :
    appIso ((preArrow P (IndexedMapping.arrowComp b c)).edge h) x =
      appIso ((IndexedMapping.arrowComp (preArrow P b) (preArrow P c)).edge h) x := by
  rw [edge_comp]
  unfold preArrow
  rw [pre_component, pre_component, pre_component]
  unfold edgeComponent along
  rw [edge_comp]
  have e : ((IndexedMapping.arrowComp b c).obj i).naturality ((P.edge h).hom.app x) =
      stackSquare ((b.obj i).naturality ((P.edge h).hom.app x))
        ((c.obj i).naturality ((P.edge h).hom.app x)) := by apply Iso.ext; rfl
  rw [e, change_stack, ← change_adjust, pasteSquare_stackSquare]
  rw [← pasteSquare_adjustSquare]
  rw [adj_refl]
  rfl
end Precompose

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

def idSq {v : b ⟶ b} (p : a ⟶ b) (V : v ≅ 𝟙 b) :=
  whiskerLeftIso p V ≪≫ ρ_ p ≪≫ (λ_ p).symm

theorem change_id {g : a ⟶ c} {n : b ⟶ c} {w : c ⟶ c}
    (e : g ≅ p ≫ n) (W : w ≅ 𝟙 c) :
    change (pasteSquare (idSq p (Iso.refl _)) (idSq n W)) e e = idSq g W := by
  apply Iso.ext
  have r : pasteSquare (idSq p (Iso.refl _)) (idSq n W) = idSq (p ≫ n) W := by
    apply Iso.ext
    dsimp [idSq, pasteSquare]
    simp only [whiskerLeft_id, Category.id_comp]
    bicategory
  rw [r]
  dsimp [idSq, change, adjustSquare]
  rw [← whisker_exchange_assoc, Category.assoc]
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
  (a : IndexedMapping.ArrowCore H K)
  {i j k : I} (h : i < j) (q : j < k)

theorem edge_id (H : IndexedMapTriple.Map S T) (x : S.fiber j) :
    appIso ((IndexedMapping.arrowId H).edge h) x =
      idSq ((H.edge h).hom.app x) ((T.restriction h).mapId _) := by
  apply Iso.ext
  simp [appIso, IndexedMapping.arrowId, IndexedMapping.arrowCoreId, identitySquare,
    pre, post, postId, idSq, preTrans, Category.assoc]

theorem pre_edge_id (H : IndexedMapTriple.Map S T) (x : F.fiber j) :
    appIso ((preArrow P (IndexedMapping.arrowId H)).edge h) x =
      appIso ((IndexedMapping.arrowId (compose P H)).edge h) x := by
  rw [edge_id]
  unfold preArrow
  rw [pre_component]
  unfold edgeComponent along
  rw [edge_id]
  have e : ((IndexedMapping.arrowId H).obj i).naturality ((P.edge h).hom.app x) =
      idSq ((H.obj i).map ((P.edge h).hom.app x)) (Iso.refl _) := by
    apply Iso.ext
    simp [IndexedMapping.arrowId, IndexedMapping.arrowCoreId, idSq]
  rw [e]
  exact change_id _ _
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
  (a : IndexedMapping.ArrowCore H K)
  {i j k : I} (h : i < j) (q : j < k)

theorem refl_square {X Y : Type} [Bicategory.{0,0} X] [Bicategory.{0,0} Y]
    (R : Pseudofunctor X Y) {a b : Y} {c d : X}
    {l : a ⟶ b} {r : c ⟶ d} {p : a ⟶ R.obj c} {q : b ⟶ R.obj d}
    {m n : p ≫ R.map r ⟶ l ≫ q} (e : m = n) :
    m ≫ 𝟙 l ▷ q = p ◁ R.map₂ (𝟙 r) ≫ n := by simp [e]

def identity (H : IndexedMapTriple.Map S T) :
    preArrow P (IndexedMapping.arrowId H) ≅ IndexedMapping.arrowId (compose P H) :=
  IndexedMapping.cellIso (fun i => (pre (P.obj i)).mapId (H.obj i)) (by
    intro i j h
    ext x
    have e := congrArg Iso.hom (pre_edge_id P h H x)
    exact refl_square (T.restriction h) e)

def comp (b : IndexedMapping.Arrow H K) (c : IndexedMapping.Arrow K J) :
    preArrow P (IndexedMapping.arrowComp b c) ≅ IndexedMapping.arrowComp (preArrow P b) (preArrow P c) :=
  IndexedMapping.cellIso (fun i => (pre (P.obj i)).mapComp (b.obj i) (c.obj i)) (by
    intro i j h
    ext x
    have e := congrArg Iso.hom (pre_edge_comp P h b c x)
    exact refl_square (T.restriction h) e)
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
  (a : IndexedMapping.ArrowCore H K)
  {i j k : I} (h : i < j) (q : j < k)

def precompose : Pseudofunctor (IndexedMapTriple.Map S T) (IndexedMapTriple.Map F T) where
  obj := compose P
  map := preArrow P
  map₂ := preCell P
  mapId := identity P
  mapComp := comp P
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left := by
    intro a b c f g h η
    exact IndexedMapping.Cell.ext (fun i =>
      (pre (P.obj i)).map₂_whisker_left (f.obj i) (η.obj i))
  map₂_whisker_right := by
    intro a b c f g η h
    exact IndexedMapping.Cell.ext (fun i =>
      (pre (P.obj i)).map₂_whisker_right (η.obj i) (h.obj i))
  map₂_associator := by
    intro a b c d f g h
    exact IndexedMapping.Cell.ext (fun i =>
      (pre (P.obj i)).map₂_associator (f.obj i) (g.obj i) (h.obj i))
  map₂_left_unitor := by
    intro a b f
    exact IndexedMapping.Cell.ext (fun i =>
      (pre (P.obj i)).map₂_left_unitor (f.obj i))
  map₂_right_unitor := by
    intro a b f
    exact IndexedMapping.Cell.ext (fun i =>
      (pre (P.obj i)).map₂_right_unitor (f.obj i))

def byUnit {α : Type} [DecidableEq α] (F T : Diagram (Finset α)) :=
  precompose (T := T) (IndexedCompletionUnit.unit F)
end Precompose

end SquareKit.FiniteOverlap
