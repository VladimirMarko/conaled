import SquareKit.FiniteOverlap.Precomposition

/-! Detecting the pair equation on chains starting at a singleton. -/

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
  {a₀ a₁ b₀ b₁ c₀ c₁ : B}
  {d₀ p₀ : a₀ ⟶ a₁} {d₁ p₁ : b₀ ⟶ b₁} {d₂ p₂ : c₀ ⟶ c₁}
  {u : a₀ ⟶ b₀} {v : a₁ ⟶ b₁} {s : b₀ ⟶ c₀} {t : b₁ ⟶ c₁}
  (χ₀ : d₀ ⟶ p₀) (χ₁ : d₁ ⟶ p₁) (χ₂ : d₂ ⟶ p₂)
  (qd : d₀ ≫ v ≅ u ≫ d₁) (qp : p₀ ≫ v ≅ u ≫ p₁)
  (rd : d₁ ≫ t ≅ s ≫ d₂) (rp : p₁ ≫ t ≅ s ≫ p₂)

theorem bottom_iff (e : Bicategory.Equivalence a₀ b₀) (he : e.hom = u)
    (h : χ₀ ▷ v ≫ qp.hom = qd.hom ≫ u ◁ χ₁) :
    χ₀ ▷ (v ≫ t) ≫ (stackSquare qp rp).hom =
      (stackSquare qd rd).hom ≫ (u ≫ s) ◁ χ₂ ↔
    χ₁ ▷ t ≫ rp.hom = rd.hom ≫ s ◁ χ₂ := by
  refine ⟨?_, fun k => stackSquare_coherence _ _ _ _ _ _ _ h k⟩
  subst u
  intro w
  dsimp [stackSquare] at w
  simp only [comp_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc] at w
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc] at w
  apply (HomWhiskering.left e.hom c₁).map_injective
  simp only [cancel_epi, cancel_mono] at w
  exact w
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

theorem lower (e : Bicategory.Equivalence a c) (he : e.hom = r)
    (h : Cube A B C D M N) :
    Cube A (pasteSquare B E) (pasteSquare C F) G (stackSquare M H) (stackSquare N J) ↔
      Cube D E F G H J := by
  rw [rotate, cube_iff] at h
  rw [rotate, cube_iff, rotate D, cube_iff, paste_symm, paste_symm,
    ← pasteSquare_stackSquare, ← pasteSquare_stackSquare]
  exact bottom_iff _ _ _ _ _ _ _ e he h

theorem upper (e : Bicategory.Equivalence h l) (he : e.hom = m')
    (k : Cube D E F G H J) :
    Cube A (pasteSquare B E) (pasteSquare C F) G (stackSquare M H) (stackSquare N J) ↔
      Cube A B C D M N := by
  rw [rotate, cube_iff] at k
  rw [rotate, cube_iff, rotate A B, cube_iff, paste_symm, paste_symm,
    ← pasteSquare_stackSquare, ← pasteSquare_stackSquare]
  exact stack_iff _ _ _ _ _ _ _ e he k

theorem flip : Cube A B C D M N ↔ Cube C D A B M.symm N.symm := by
  rw [cube_iff, cube_iff]
  conv =>
    rhs
    rw [← cancel_epi (M.hom ▷ z), ← cancel_mono (u ◁ N.hom)]
    simp [Category.assoc]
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

theorem cube_change_h {p₀ : a ⟶ b} {p₁ : e ⟶ f} {s₀ : c ⟶ d} {s₁ : g ⟶ h}
    (L : p₀ ≅ p) (R : s₀ ≅ s) (l : p₁ ≅ p') (j : s₁ ≅ s') :
    Cube (change A L l) B C (change D R j) (change M L R) (change N l j) ↔
      Cube A B C D M N := by
  rw [flip, flip A B]
  exact cube_change _ _ _ _ _ _ _ _ _ _

theorem change_iff {p₀ : a ⟶ b} {p₁ : e ⟶ f}
    (L : p₀ ≅ p) (R : p₁ ≅ p') (a' : p₀ ≫ v ≅ u ≫ p₁) :
    a' = change A L R ↔ L.hom ▷ v ≫ A.hom = a'.hom ≫ u ◁ R.hom := by
  rw [Iso.ext_iff]
  dsimp [change, adjustSquare]
  rw [← cancel_mono (u ◁ R.hom)]
  simp [Category.assoc, eq_comm]

theorem mapped_cube {Y : Type} [Bicategory.{0,0} Y] (F : Pseudofunctor X Y) :
    Cube (mapSquare F A) (mapSquare F B) (mapSquare F C) (mapSquare F D)
      (mapSquare F M) (mapSquare F N) ↔
    F.map₂ (M.hom ▷ z ≫ (pasteSquare C D).hom) =
      F.map₂ ((pasteSquare A B).hom ≫ u ◁ N.hom) := by
  rw [← mapped, map_paste, map_paste, cube_iff]
  conv =>
    lhs
    rw [← cancel_epi ((F.mapComp p q).hom ▷ F.map z), ← cancel_mono (F.map u ◁ (F.mapComp r' s').inv)]
  dsimp [mapSquare]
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

theorem paste_cube (h : Cube C D A B M.symm N.symm) (k : Cube F G D E H.symm J.symm) :
    Cube (pasteSquare C F) G A (pasteSquare B E)
      (pasteSquare M.symm H.symm) (pasteSquare N.symm J.symm) := by
  rw [flip, paste_symm, paste_symm]
  exact stack_cube _ _ _ _ _ _ _ _ _ _ _ ((flip _ _ _ _ _ _).mp h) ((flip _ _ _ _ _ _).mp k)

theorem paste_cancel (e : Bicategory.Equivalence h l) (he : e.hom = m')
    (k : Cube F G D E H.symm J.symm) :
    Cube (pasteSquare C F) G A (pasteSquare B E)
      (pasteSquare M.symm H.symm) (pasteSquare N.symm J.symm) ↔
      Cube C D A B M.symm N.symm := by
  rw [flip, paste_symm, paste_symm, flip C D]
  exact upper _ _ _ _ _ _ _ _ _ _ _ e he ((flip _ _ _ _ _ _).mp k)
end SquareCoherence

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {X Y : Type} [Bicategory.{0,0} X] [Bicategory.{0,0} Y]
  {P Q : Pseudofunctor Y X} (η : P ⟶ Q) {a b c : Y} {p : a ⟶ b} {q : b ⟶ c}
  {i j k l m n : X} {s : i ⟶ j} {t : j ⟶ k} {s' : l ⟶ m} {t' : m ⟶ n}
  {u : i ⟶ l} {v : j ⟶ m} {w : k ⟶ n}
  {f : P.obj a ⟶ i} {g : P.obj b ⟶ j} {h : P.obj c ⟶ k}
  {f' : Q.obj a ⟶ l} {g' : Q.obj b ⟶ m} {h' : Q.obj c ⟶ n}
  (A : f ≫ u ≅ η.app a ≫ f') (B : g ≫ v ≅ η.app b ≫ g') (C : h ≫ w ≅ η.app c ≫ h')
  (D : s ≫ v ≅ u ≫ s') (E : t ≫ w ≅ v ≫ t')
  (M : P.map p ≫ g ≅ f ≫ s) (N : Q.map p ≫ g' ≅ f' ≫ s')
  (H : P.map q ≫ h ≅ g ≫ t) (J : Q.map q ≫ h' ≅ g' ≫ t')

theorem route_cube :
    Cube (η.naturality (p ≫ q)) C A (pasteSquare D E) (route P M H) (route Q N J) ↔
    Cube (pasteSquare (η.naturality p) (η.naturality q)) C A (pasteSquare D E)
      (pasteSquare M H) (pasteSquare N J) := by
  have e := cube_change_h (pasteSquare (η.naturality p) (η.naturality q)) C A
    (pasteSquare D E) (pasteSquare M H) (pasteSquare N J)
    (P.mapComp _ _) (Iso.refl _) (Q.mapComp _ _) (Iso.refl _)
  have a : change (pasteSquare (η.naturality p) (η.naturality q)) (P.mapComp _ _) (Q.mapComp _ _) =
      η.naturality (p ≫ q) := by
    apply Iso.ext
    simp [change, adjustSquare, pasteSquare, η.naturality_comp_hom]
  have d : change (pasteSquare D E) (Iso.refl _) (Iso.refl _) = pasteSquare D E := by
    unfold change
    rw [adj_refl]
    rfl
  rw [a,d] at e
  have w {a b c d : X} {p p' : a ⟶ b} {q : c ⟶ d} {u : a ⟶ c} {v : b ⟶ d}
      (A : p ≫ v ≅ u ≫ q) (L : p' ≅ p) :
      change A L (Iso.refl _) = whiskerRightIso L v ≪≫ A := by
    apply Iso.ext
    simp [change, adjustSquare]
  rw [w, w] at e
  exact e

theorem route_cancel (e : Bicategory.Equivalence m n) (he : e.hom = t')
    (k : Cube (η.naturality q) C B E H J) :
    Cube (η.naturality (p ≫ q)) C A (pasteSquare D E) (route P M H) (route Q N J) ↔
      Cube (η.naturality p) B A D M N := by
  rw [route_cube]
  exact paste_cancel _ _ _ _ M.symm N.symm _ _ _ H.symm J.symm e he k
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
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : S.fiber l)
set_option quotPrecheck false
local notation "g" => ((a.obj l).app x)
local notation "v" => ((H.obj l).obj x)
local notation "c" => ((S.comparison q r).hom.app x)
local notation "Y" => ((S.restriction r).obj x)
local notation "A" => ((a.obj i).naturality (((S.comparison h q).hom.app Y) ≫
  (S.comparison (lt_trans h q) r).hom.app x))
local notation "D" => (pasteSquare ((T.comparison h q).hom.naturality ((T.restriction r).map g)).symm
  ((T.comparison (lt_trans h q) r).hom.naturality g).symm)
local notation "A'" => ((a.obj i).naturality ((S.restriction h).map c ≫
  (S.comparison h (lt_trans q r)).hom.app x))
local notation "D'" => (pasteSquare (mapSquare (T.restriction h) ((T.comparison q r).hom.naturality g).symm)
  ((T.comparison h (lt_trans q r)).hom.naturality g).symm)
local notation "B" => (appIso (a.edge (lt_trans h (lt_trans q r))) x)

def longSquare :=
  pasteSquare (appIso (a.edge h) ((S.restriction q).obj Y)) (mapSquare (T.restriction h) (pathSquare a q r x))

theorem route_eq (H : IndexedMapTriple.Map S T) :
    left H.toPairData h q r x =
      change (right H.toPairData h q r x) ((H.obj i).map₂Iso (assoc S.toCore h q r x))
        (assoc T.toCore h q r ((H.obj l).obj x)) :=
  (change_iff _ _ _ _).mpr ((compatible_iff _ _ _ _ _).mp (H.triple h q r x))

theorem routes :
    Cube A B (longSquare a h q r x) D (left H.toPairData h q r x) (left K.toPairData h q r x) ↔
    Cube A' B (longSquare a h q r x) D' (right H.toPairData h q r x) (right K.toPairData h q r x) := by
  have e : A = change A' ((H.obj i).map₂Iso (assoc S.toCore h q r x))
      ((K.obj i).map₂Iso (assoc S.toCore h q r x)) :=
    (change_iff _ _ _ _).mpr ((a.obj i).naturality_naturality (assoc S.toCore h q r x).hom)
  have d : D = change D' (assoc T.toCore h q r v) (assoc T.toCore h q r ((K.obj l).obj x)) :=
    (change_iff _ _ _ _).mpr (TripleNaturalityLaw.component_naturality
      _ _ _ _ _ _ _ _ _ _ (T.associativity h q r) g)
  rw [route_eq, route_eq, e, d, cube_change_h]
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
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : S.fiber l)
set_option quotPrecheck false
local notation "g" => ((a.obj l).app x)
local notation "v" => ((H.obj l).obj x)
local notation "c" => ((S.comparison q r).hom.app x)
local notation "Y" => ((S.restriction r).obj x)
local notation "A" => ((a.obj i).naturality (((S.comparison h q).hom.app Y) ≫
  (S.comparison (lt_trans h q) r).hom.app x))
local notation "D" => (pasteSquare ((T.comparison h q).hom.naturality ((T.restriction r).map g)).symm
  ((T.comparison (lt_trans h q) r).hom.naturality g).symm)
local notation "A'" => ((a.obj i).naturality ((S.restriction h).map c ≫
  (S.comparison h (lt_trans q r)).hom.app x))
local notation "D'" => (pasteSquare (mapSquare (T.restriction h) ((T.comparison q r).hom.naturality g).symm)
  ((T.comparison h (lt_trans q r)).hom.naturality g).symm)
local notation "B" => (appIso (a.edge (lt_trans h (lt_trans q r))) x)

theorem raw_first_cube (e : PairLaw a h q Y) :
    Cube ((a.obj i).naturality ((S.comparison h q).hom.app Y))
      (pathSquare a (lt_trans h q) r x)
      (pasteSquare (pathSquare a h q Y)
        (mapSquare (T.restriction h) (mapSquare (T.restriction q) (appIso (a.edge r) x))))
      ((T.comparison h q).hom.naturality ((T.restriction r).map g)).symm
      (rawFirst H.toPairData h q r x) (rawFirst K.toPairData h q r x) := by
  have n := stack_nat (appIso (a.edge r) x) (T.comparison h q).hom
  rw [map_comp] at n
  have w := (rotate _ _ _ _ _ _).mp n
  exact stack_cube _ _ _ _ _ _ _ _ _ _ _ e ((flip _ _ _ _ _ _).mp w)

theorem path_expand :
    longSquare a h q r x =
      change (pasteSquare (pathSquare a h q Y)
        (mapSquare (T.restriction h) (mapSquare (T.restriction q) (appIso (a.edge r) x))))
        (expand H.toPairData h q r x) (expand K.toPairData h q r x) := by
  unfold longSquare pathSquare change expand TripleSquare.flatten
  rw [map_paste]
  apply Iso.ext
  dsimp [adjustSquare, pasteSquare]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight]
  erw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  bicategory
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
  {i j k l : I} (h : i < j) (q : j < k) (r : k < l) (x : S.fiber l)
set_option quotPrecheck false
local notation "g" => ((a.obj l).app x)
local notation "v" => ((H.obj l).obj x)
local notation "c" => ((S.comparison q r).hom.app x)
local notation "Y" => ((S.restriction r).obj x)
local notation "A" => ((a.obj i).naturality (((S.comparison h q).hom.app Y) ≫
  (S.comparison (lt_trans h q) r).hom.app x))
local notation "D" => (pasteSquare ((T.comparison h q).hom.naturality ((T.restriction r).map g)).symm
  ((T.comparison (lt_trans h q) r).hom.naturality g).symm)
local notation "A'" => ((a.obj i).naturality ((S.restriction h).map c ≫
  (S.comparison h (lt_trans q r)).hom.app x))
local notation "D'" => (pasteSquare (mapSquare (T.restriction h) ((T.comparison q r).hom.naturality g).symm)
  ((T.comparison h (lt_trans q r)).hom.naturality g).symm)
local notation "B" => (appIso (a.edge (lt_trans h (lt_trans q r))) x)

theorem left_cube (e : PairLaw a h q Y) (d : PairLaw a (lt_trans h q) r x) :
    Cube A B (longSquare a h q r x) D (left H.toPairData h q r x) (left K.toPairData h q r x) := by
  have u := raw_first_cube a h q r x e
  have w := (cube_change _ _ _ _ _ _ (expand H.toPairData h q r x) (Iso.refl _)
    (expand K.toPairData h q r x) (Iso.refl _)).mpr u
  rw [← path_expand] at w
  have aux {X : Type} [Bicategory.{0,0} X] {a b cc d : X}
      {p : a ⟶ b} {q : cc ⟶ d} {u : a ⟶ cc} {vv : b ⟶ d}
      (aa : p ≫ vv ≅ u ≫ q) : change aa (Iso.refl _) (Iso.refl _) = aa := by
    unfold change
    rw [adj_refl]
    rfl
  rw [aux] at w
  let z := StrictRestrictionCone.appEquivalence
    (T.comparison (lt_trans h q) r) ((K.obj l).obj x)
  exact (route_cancel _ _ _ _ _ _ _ _ _ _ z rfl d).mpr w

theorem propagate (e : PairLaw a h q Y) (d : PairLaw a (lt_trans h q) r x)
    (m : PairLaw a h (lt_trans q r) x) :
    Cube (mapSquare (T.restriction h) ((a.obj j).naturality c))
      (mapSquare (T.restriction h) (appIso (a.edge (lt_trans q r)) x))
      (mapSquare (T.restriction h) (pathSquare a q r x))
      (mapSquare (T.restriction h) ((T.comparison q r).hom.naturality g).symm)
      (mapSquare (T.restriction h) (pair H.toPairData q r x))
      (mapSquare (T.restriction h) (pair K.toPairData q r x)) := by
  have w := (routes a h q r x).mp (left_cube a h q r x e d)
  let z := StrictRestrictionCone.appEquivalence
    (T.comparison h (lt_trans q r)) ((K.obj l).obj x)
  have t := (route_cancel _ _ _ _ _ _ _ _ _ _ z rfl m).mp w
  let u := StrictRestrictionCone.appEquivalence (H.edge h)
    ((S.restriction q).obj Y)
  exact (lower _ _ _ _ _ _ _ _ _ _ _ u rfl (edge_cube a h c)).mp t
end Precompose

namespace AtomicMapping
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedMapping
open IndexedMap IndexedMapTriple IndexedMapComposition IndexedSquare
open SquareKit.PseudofunctorMapping SquareKit.PseudofunctorPostcomposition
open FiniteHigherCell SquareCoherence Precompose IndexedProduct
open scoped Pseudofunctor.StrongTrans
variable {α : Type} {S T : Diagram (Finset α)}
  (hT : IndexedCompletionUnit.Effective T)
  {H K J : IndexedMapTriple.Map S T}
  {i j k : Finset α} (h : i < j) (q : j < k)

def Wide (i : Finset α) : Prop := ∀ p : α, i ≠ {p}

theorem below (w : Wide i) (p : i) : ({p.val} : Finset α) < i :=
  lt_of_le_of_ne (Finset.singleton_subset_iff.mpr p.property) (w p.val).symm

def strict (T : Diagram (Finset α)) (w : Wide i) :=
  assemble (fun p : i => T.fiber {p.val}) (fun p => T.restriction (below w p))

include hT in
theorem strict_local (w : Wide i) : IsBiequivalence (strict T w) := by
  have e : strict T w = AtomicCover.atomicRestriction i T := by
    unfold strict AtomicCover.atomicRestriction
    congr 1
    funext p
    exact (ClosedRestriction.vertexPseudo_lt T i {p.val} _ (below w p)).symm
  rw [e]
  exact hT i

include hT in
theorem detect (w : Wide i) {x y : T.fiber i} {a b : x ⟶ y} {m n : a ⟶ b}
    (e : ∀ p : i, (T.restriction (below w p)).map₂ m = (T.restriction (below w p)).map₂ n) :
    m = n := by
  let := (strict_local hT w).2
  apply ((strict T w).mapFunctor x y).map_injective
  exact funext e

def AtomicPairs (a : IndexedMapping.ArrowCore H K) : Prop :=
  ∀ {p : α} {j k : Finset α} (h : ({p} : Finset α) < j) (q : j < k) (x : S.fiber k),
    PairLaw a h q x

include hT in
theorem all_pairs (a : IndexedMapping.ArrowCore H K) (e : AtomicPairs a) (x : S.fiber k) :
    PairLaw a h q x := by
  by_cases w : Wide i
  · unfold PairLaw
    rw [cube_iff]
    apply detect hT w
    intro p
    exact (mapped_cube _ _ _ _ _ _ _).mp (propagate a (below w p) h q x
      (e _ _ _) (e _ _ _) (e _ _ _))
  · unfold Wide at w
    push Not at w
    obtain ⟨p, rfl⟩ := w
    exact e h q x
end AtomicMapping

end SquareKit.FiniteOverlap
