import SquareKit.FiniteOverlap.Inverse

/-! Transport of transformations over a composite map. -/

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
variable {X : Type} [Bicategory.{0,0} X]
  {a b c d e f g h : X} {p : a ⟶ b} {q : b ⟶ d} {r : a ⟶ c} {s : c ⟶ d}
  {p' : e ⟶ f} {q' : f ⟶ h} {r' : e ⟶ g} {s' : g ⟶ h}
  {u : a ⟶ e} {v : b ⟶ f} {w : c ⟶ g} {z : d ⟶ h}
  (A : p ≫ v ≅ u ≫ p') (B : q ≫ z ≅ v ≫ q')
  (C : r ≫ w ≅ u ≫ r') (D : s ≫ z ≅ w ≫ s')
  (M : p ≫ q ≅ r ≫ s) (N : p' ≫ q' ≅ r' ≫ s')

def Cube : Prop := stackSquare A N = adjustSquare (stackSquare M D) C.symm B.symm

theorem cube_iff : Cube A B C D M N ↔
    M.hom ▷ z ≫ (pasteSquare C D).hom = (pasteSquare A B).hom ≫ u ◁ N.hom := by
  unfold Cube
  rw [Iso.ext_iff]
  dsimp [stackSquare, adjustSquare, pasteSquare]
  simp only [Category.assoc]
  conv =>
    lhs
    rw [← cancel_epi (p ◁ B.hom), ← cancel_epi (α_ p q z).hom, ← cancel_mono (α_ u r' s').hom]
    simp [Category.assoc, -inv_whiskerLeft]
  exact eq_comm
end SquareCoherence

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

theorem rotate : Cube A B C D M N ↔ Cube M B.symm C.symm N A D := by
  rw [cube_iff M]
  unfold Cube
  rw [Iso.ext_iff]
  dsimp [stackSquare, adjustSquare, pasteSquare]
  simp only [Category.assoc]
  conv =>
    lhs
    rw [← cancel_epi (α_ p v q').hom, ← cancel_mono (C.inv ▷ s'), ← cancel_mono (α_ r w s').hom]
    simp [Category.assoc]
end SquareCoherence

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

variable {i j k l : X} {t : c ⟶ i} {m : d ⟶ j} {n : i ⟶ j}
  {t' : g ⟶ k} {m' : h ⟶ l} {n' : k ⟶ l}
  {y : i ⟶ k} {x : j ⟶ l}
  (E : m ≫ x ≅ z ≫ m') (F : t ≫ y ≅ w ≫ t') (G : n ≫ x ≅ y ≫ n')
  (H : s ≫ m ≅ t ≫ n) (J : s' ≫ m' ≅ t' ≫ n')

theorem paste_symm : (pasteSquare A B).symm = stackSquare A.symm B.symm := by
  apply Iso.ext
  simp [pasteSquare, stackSquare]

theorem stack_cube (h : Cube A B C D M N) (k : Cube D E F G H J) :
    Cube A (pasteSquare B E) (pasteSquare C F) G (stackSquare M H) (stackSquare N J) := by
  rw [rotate, cube_iff] at *
  have e := stackSquare_coherence A.hom D.hom G.hom _ _ _ _ h k
  rw [pasteSquare_stackSquare, pasteSquare_stackSquare] at e
  rw [paste_symm, paste_symm]
  exact e
end SquareCoherence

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

def change {q₀ : b ⟶ d} {q₁ : f ⟶ h} (e : q₀ ≅ q) (f : q₁ ≅ q') :
    q₀ ≫ z ≅ v ≫ q₁ := (adjustSquare B.symm e f).symm

theorem cube_change {q₀ : b ⟶ d} {q₁ : f ⟶ h} {r₀ : a ⟶ c} {r₁ : e ⟶ g}
    (L : r₀ ≅ r) (R : q₀ ≅ q) (l : r₁ ≅ r') (j : q₁ ≅ q') :
    Cube A (change B R j) (change C L l) D (adjustSquare M L R) (adjustSquare N l j) ↔
      Cube A B C D M N := by
  rw [rotate, cube_iff, rotate A B, cube_iff]
  unfold change
  erw [pasteSquare_adjustSquare, pasteSquare_adjustSquare]
  exact adjust_iff _ _ _ _ _ _
end SquareCoherence

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {X Y : Type} [Bicategory.{0,0} X] [Bicategory.{0,0} Y]
  {F G : Pseudofunctor X Y} (η : F ⟶ G)
  {a b c d : X} {p : a ⟶ b} {q : b ⟶ d} {r : a ⟶ c} {s : c ⟶ d}
  (m : p ≫ q ≅ r ≫ s)
  {i j k l : Y} {t : F.obj c ⟶ i} {n : i ⟶ j} {w : F.obj d ⟶ j}
  {t' : G.obj c ⟶ k} {n' : k ⟶ l} {w' : G.obj d ⟶ l}
  {u : i ⟶ k} {v : j ⟶ l}
  (B : w ≫ v ≅ η.app d ≫ w') (C : t ≫ u ≅ η.app c ≫ t') (D : n ≫ v ≅ u ≫ n')
  (M : F.map s ≫ w ≅ t ≫ n) (N : G.map s ≫ w' ≅ t' ≫ n')
  {q₀ : F.obj b ⟶ j} {q₁ : G.obj b ⟶ l} {r₀ : F.obj a ⟶ i} {r₁ : G.obj a ⟶ k}
  (L : r₀ ≅ F.map r ≫ t) (R : q₀ ≅ F.map q ≫ w)
  (l₀ : r₁ ≅ G.map r ≫ t') (j₀ : q₁ ≅ G.map q ≫ w')

def along := change (pasteSquare (η.naturality q) B) R j₀

theorem cube_lift (h : Cube (η.naturality s) B C D M N) :
    Cube (η.naturality p) (along η B R j₀) (along η C L l₀) D
      (adjustSquare (liftSquare F m M) L R) (adjustSquare (liftSquare G m N) l₀ j₀) :=
  (cube_change _ _ _ _ _ _ _ _ _ _).mpr
    (stack_cube _ _ _ _ _ _ _ _ _ _ _ (stack_nat m η) h)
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

theorem edge_cube {x y : S.fiber j} (f : x ⟶ y) :
    Cube ((a.obj i).naturality ((S.restriction h).map f))
      (appIso (a.edge h) y) (appIso (a.edge h) x)
      (mapSquare (T.restriction h) ((a.obj j).naturality f))
      ((H.edge h).hom.naturality f) ((K.edge h).hom.naturality f) :=
  change_nat (a.edge h).symm f

def edgeComponent (x : F.fiber j) :=
  along (a.obj i) (appIso (a.edge h) ((P.obj j).obj x))
    (composeApp P.toRawMap H.toRawMap h x) (composeApp P.toRawMap K.toRawMap h x)

theorem pre_cube {x y : F.fiber j} (f : x ⟶ y) :
    Cube ((a.obj i).naturality ((P.obj i).map ((F.restriction h).map f)))
      (edgeComponent P a h y) (edgeComponent P a h x)
      (mapSquare (T.restriction h) ((a.obj j).naturality ((P.obj j).map f)))
      (((compose P H).edge h).hom.naturality f) (((compose P K).edge h).hom.naturality f) := by
  have e := cube_lift (a.obj i) ((P.edge h).hom.naturality f) _ _ _ _ _
    (composeApp P.toRawMap H.toRawMap h x) (composeApp P.toRawMap H.toRawMap h y)
    (composeApp P.toRawMap K.toRawMap h x) (composeApp P.toRawMap K.toRawMap h y)
    (edge_cube a h ((P.obj j).map f))
  rw [← edge_nat, ← edge_nat] at e
  exact e
end Precompose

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

theorem rel_of_cube (h : Cube A B C D M N) :
    p ◁ B.hom ≫ (stackSquare A N).hom = (stackSquare M D).hom ≫ C.hom ▷ s' := by
  unfold Cube at h
  rw [h]
  simp [adjustSquare]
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

def preCore : IndexedMapping.ArrowCore (compose P H) (compose P K) where
  obj i := preTrans (P.obj i) (a.obj i)
  edge h := Pseudofunctor.StrongTrans.isoMk (edgeComponent P a h)
    (fun f => rel_of_cube _ _ _ _ _ _ (pre_cube P a h f))

theorem pre_component (x : F.fiber j) :
    appIso ((preCore P a).edge h) x = edgeComponent P a h x := by
  apply Iso.ext
  rfl
end Precompose

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {X : Type} [Bicategory.{0,0} X]
  {a b c d e f g h : X} {p : a ⟶ b} {q : b ⟶ d} {r : a ⟶ c} {s : c ⟶ d}
  {p' : e ⟶ f} {q' : f ⟶ h} {r' : e ⟶ g} {s' : g ⟶ h}
  {u : a ⟶ e} {v : b ⟶ f} {w : c ⟶ g} {z : d ⟶ h}
  (A : p ≫ v ≅ u ≫ p') (B : q ≫ z ≅ v ≫ q')
  (C : r ≫ w ≅ u ≫ r') (D : s ≫ z ≅ w ≫ s')
  {i j : X} {k : c ⟶ i} {l : i ⟶ d} {k' : g ⟶ j} {l' : j ⟶ h} {t : i ⟶ j}
  (E : k ≫ t ≅ w ≫ k') (G : l ≫ z ≅ t ≫ l')
  (M : p ≫ q ≅ r ≫ k ≫ l) (N : p' ≫ q' ≅ r' ≫ k' ≫ l')

theorem pair_cube_iff :
    Cube A B (pasteSquare C E) G (M ≪≫ (α_ _ _ _).symm) (N ≪≫ (α_ _ _ _).symm) ↔
    M.hom ▷ z ≫ (pasteSquare C (pasteSquare E G)).hom =
      (pasteSquare A B).hom ≫ u ◁ N.hom := by
  have e : (α_ r k l).inv ▷ z ≫ (pasteSquare (pasteSquare C E) G).hom =
      (pasteSquare C (pasteSquare E G)).hom ≫ u ◁ (α_ r' k' l').inv := by
    dsimp [pasteSquare]
    bicategory
  rw [cube_iff]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc, e]
  simp only [← Category.assoc, cancel_mono]
end SquareCoherence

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

theorem transpose (h : Cube A B C D M N) :
    stackSquare C.symm D.symm =
      adjustSquare (stackSquare A.symm B.symm) M.symm N.symm := by
  rw [← paste_symm, ← paste_symm]
  suffices w : pasteSquare C D = (adjustSquare (pasteSquare A B).symm M.symm N.symm).symm from congrArg Iso.symm w
  apply Iso.ext
  have e := (cube_iff _ _ _ _ _ _).mp h
  dsimp [adjustSquare]
  rw [← cancel_epi (M.hom ▷ z)]
  simpa [Category.assoc] using e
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

def pathSquare (x : S.fiber k) :=
  pasteSquare (appIso (a.edge h) ((S.restriction q).obj x))
    (mapSquare (T.restriction h) (appIso (a.edge q) x))

def PairLaw (x : S.fiber k) :=
  Cube ((a.obj i).naturality ((S.comparison h q).hom.app x))
    (appIso (a.edge (lt_trans h q)) x) (pathSquare a h q x)
    ((T.comparison h q).hom.naturality ((a.obj k).app x)).symm
    (pair H.toPairData h q x) (pair K.toPairData h q x)

theorem law (a : IndexedMapping.Arrow H K) (x : S.fiber k) :
    PairLaw a.toArrowCore h q x :=
  (pair_cube_iff _ _ _ _ _ _ _).mpr (a.pair h q x)
end Precompose

end SquareKit.FiniteOverlap
