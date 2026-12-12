import SquareKit.FiniteOverlap.CompositionStack

/-! Exchange for the first comparison in a composite. -/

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
  (A : u ≫ p' ≅ p ≫ v) (B : v ≫ q' ≅ q ≫ z)
  (C : u ≫ r' ≅ r ≫ w) (D : w ≫ s' ≅ s ≫ z)
  (M : p ≫ q ≅ r ≫ s) (N : p' ≫ q' ≅ r' ≫ s')

theorem turn (h : (stackSquare A B).hom ≫ M.hom ▷ z =
    u ◁ N.hom ≫ (stackSquare C D).hom) :
    stackSquare M D.symm = adjustSquare (stackSquare A.symm N) C.symm B.symm := by
  apply Iso.ext
  have e := congrArg (fun t => (α_ p q z).inv ≫ (stackSquare A B).inv ≫ t ≫
    (α_ r s z).hom ≫ r ◁ D.inv ≫ (α_ r w s').inv) h
  dsimp [stackSquare, adjustSquare] at e ⊢
  simpa [Category.assoc, -inv_whiskerLeft] using e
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
def edgePath := GlobalPairClean.first H.toRawMap h q ≫ GlobalPairClean.second H.toRawMap h q

def modPair := H.pair h q ≪≫ GlobalPairClean.pastedNormalization H.toRawMap h q ≪≫
  (α_ (GlobalPairClean.first H.toRawMap h q) (GlobalPairClean.second H.toRawMap h q)
    (GlobalPairClean.third H.toRawMap h q)).symm

theorem app_modPair (a : F.fiber k) : appIso (modPair H h q) a = pair H h q a := by
  unfold modPair
  rw [GlobalPairEvaluation.appIso_trans, GlobalPairEvaluation.appIso_trans,
    GlobalPairResolvedClean.clean_component]
  exact (Iso.trans_assoc _ _ _).symm

theorem post_symm {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
    (P : Pseudofunctor A B) {C : Type} [Bicategory.{0,0} C] {G J : Pseudofunctor C A}
    (a : G ⟶ J) {x y : C} (f : x ⟶ y) :
    mapSquare P (a.naturality f).symm =
      ((PseudofunctorPostcomposition.postTrans P a).naturality f).symm := by
  apply Iso.ext
  simp [mapSquare, PseudofunctorPostcomposition.postTrans]

theorem pair_nat {a b : F.fiber k} (f : a ⟶ b) :
    stackSquare (pair H h q a) ((S.comparison h q).hom.naturality ((H.obj k).map f)).symm =
      adjustSquare (stackSquare (mapSquare (H.obj i) ((F.comparison h q).hom.naturality f).symm)
        (pair H h q b)) ((edgePath H h q).naturality f).symm
          ((H.edge (lt_trans h q)).hom.naturality f).symm := by
  rw [← app_modPair, ← app_modPair, post_symm]
  have e := (modPair H h q).hom.as.naturality f
  exact turn ((PseudofunctorPostcomposition.postTrans (H.obj i)
    (F.comparison h q).hom).naturality f) ((H.edge (lt_trans h q)).hom.naturality f)
    ((edgePath H h q).naturality f) ((S.comparison h q).hom.naturality ((H.obj k).map f))
    (appIso (modPair H h q) a) (appIso (modPair H h q) b) e.symm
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

variable {P Q : Pseudofunctor B C} (η : P ⟶ Q)
theorem nat_adjust {f : a₀ ⟶ a₂} (e : f ≅ h₁ ≫ h₂) :
    (η.naturality f).symm =
      adjustSquare (stackSquare (η.naturality h₁).symm (η.naturality h₂).symm)
        (P.map₂Iso e ≪≫ P.mapComp _ _) (Q.map₂Iso e ≪≫ Q.mapComp _ _) := by
  rw [← adjustSquare_trans, ← naturality_symm_comp]
  apply Iso.ext
  have n := η.naturality_naturality e.inv
  have a := congrArg (fun z => η.app a₀ ◁ Q.map₂ e.hom ≫ (η.naturality (h₁ ≫ h₂)).inv ≫ z ≫
    (η.naturality f).inv) n
  dsimp [adjustSquare]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← Q.map₂_comp, Iso.hom_inv_id,
    Q.map₂_id, whiskerLeft_id, Category.id_comp] at a
  exact a.symm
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
def rawFirst := stackSquare (pair H h q ((F.restriction r).obj x))
    ((S.comparison h q).hom.naturality ((H.edge r).hom.app x)).symm

def expand := TripleSquare.flatten
    (u := (H.edge h).hom.app ((F.restriction q).obj ((F.restriction r).obj x)))
    ((S.restriction h).mapComp ((H.edge q).hom.app ((F.restriction r).obj x))
      ((S.restriction q).map ((H.edge r).hom.app x)))

def flatJoin :=
  across (joinPair H K h q ((F.restriction r).obj x))
    ((((T.restriction q).comp (T.restriction h))).map₂Iso (composeApp H.toRawMap K.toRawMap r x)) ≪≫
    (separate _ _ ((edgePath K h q).naturality ((H.edge r).hom.app x))
      ((K.obj i).mapComp ((edgePath H h q).app ((F.restriction r).obj x)) _)
      (((T.restriction q).comp (T.restriction h)).mapComp _ _)).symm

theorem rawFirst_comp :
    rawFirst HK h q r x =
      adjustSquare (liftSquare (K.obj i) (rawFirst H h q r x)
        (rawFirst K h q r ((H.obj l).obj x)))
        (flatJoin H K h q r x) (joinPair H K (lt_trans h q) r x) := by
  unfold rawFirst
  rw [pair_comp]
  erw [nat_adjust (T.comparison h q).hom (composeApp H.toRawMap K.toRawMap r x)]
  unfold liftSquare
  rw [mapSquare_stackSquare]
  have n := pair_nat K h q ((H.edge r).hom.app x)
  refine (swap_total _ _ _ _ _ _ _ _ n _ _ _ _ ((K.obj i).mapComp _ _) ((K.obj i).mapComp _ _) _ _).trans ?_
  unfold flatJoin joinPair joinPath across
  simp only [Iso.trans_assoc]
  rfl
end IndexedSquare

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
variable {B : Type} [Bicategory.{0,0} B]
  {x₀ x₁ x₂ x₃ y₁ y₂ y₃ z₂ z₃ t : B}
  (a : x₀ ⟶ x₁) {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃}
  {u : x₁ ⟶ y₁} {v : x₂ ⟶ y₂} {w : x₃ ⟶ y₃}
  {d : y₁ ⟶ y₂} {e : y₂ ⟶ y₃} {m : y₂ ⟶ z₂}
  {n : y₃ ⟶ z₃} {g : z₂ ⟶ z₃} (f : z₃ ⟶ t)
  (I : b ≫ v ≅ u ≫ d) (K : c ≫ w ≅ v ≫ e) (J : e ≫ n ≅ m ≫ g)

theorem grid :
    (α_ (a ≫ u) (d ≫ m) (g ≫ f)).symm ≪≫
      whiskerRightIso (exchange a m I.symm) _ ≪≫
      exchange (a ≫ b) f (stackSquare K J).symm =
    whiskerLeftIso _ (exchange d f J.symm) ≪≫
      exchange a (n ≫ f) (pasteSquare I K).symm ≪≫
      across (α_ a b c).symm (α_ w n f).symm := by
  apply Iso.ext
  dsimp [exchange, stackSquare, pasteSquare, across]
  let aux (p : u ≫ d ⟶ b ≫ v) (q : m ≫ g ⟶ e ≫ n) :=
    a ◁ (p ▷ (m ≫ g) ≫ (b ≫ v) ◁ q) ▷ f
  let pre : (a ≫ u) ≫ (d ≫ m) ≫ g ≫ f ≅ a ≫ ((u ≫ d) ≫ m ≫ g) ≫ f :=
    (α_ _ _ _) ≪≫ whiskerLeftIso _ (whiskerLeftIso _ ((α_ _ _ _) ≪≫
      whiskerLeftIso _ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm ≪≫
        (α_ _ _ _).symm)
  let post : a ≫ ((b ≫ v) ≫ e ≫ n) ≫ f ≅ ((a ≫ b) ≫ c) ≫ (w ≫ n) ≫ f :=
    whiskerLeftIso _ (whiskerRightIso ((α_ _ _ _) ≪≫
      whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso K.symm _ ≪≫ (α_ _ _ _))) _ ≪≫
        (α_ _ _ _) ≪≫ whiskerLeftIso _ (α_ _ _ _)) ≪≫
          (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm
  trans pre.hom ≫ aux I.inv J.inv ≫ post.hom
  · dsimp [pre, aux, post]
    bicategory
  · unfold aux
    rw [← whisker_exchange]
    dsimp [pre, post]
    bicategory
end ExchangeGrid

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
variable {B : Type} [Bicategory.{0,0} B] {a b c d : B}
  {x x' y y' z z' : a ⟶ b} {u u' v v' : b ⟶ c} {w w' : c ⟶ d}

def Rel (f : x ≅ y) (g : x' ≅ y') (i : x ≅ x') (o : y ≅ y') : Prop :=
  f ≪≫ o = i ≪≫ g

variable {f : x ≅ y} {g : x' ≅ y'} {i : x ≅ x'} {o : y ≅ y'}
theorem Rel.trans {h : y ≅ z} {k : y' ≅ z'} {p : z ≅ z'}
    (r : Rel f g i o) (s : Rel h k o p) : Rel (f ≪≫ h) (g ≪≫ k) i p := by
  unfold Rel at *
  rw [Iso.trans_assoc, s, ← Iso.trans_assoc, r, Iso.trans_assoc]

theorem Rel.inv (r : Rel f g i o) : Rel f.symm g.symm o i := by
  unfold Rel at *
  have w := congrArg (fun t => f.symm ≪≫ t ≪≫ g.symm) r
  simpa [Iso.ext_iff, Category.assoc] using w.symm

theorem Rel.mul {h : u ≅ v} {k : u' ≅ v'} {j : u ≅ u'} {p : v ≅ v'}
    (r : Rel f g i o) (s : Rel h k j p) :
    Rel (across f h) (across g k) (across i j) (across o p) := by
  unfold Rel at *
  have law {x y z : a ⟶ b} {l m n : b ⟶ c} (A : x ≅ y) (B : y ≅ z)
      (C : l ≅ m) (D : m ≅ n) :
      across A C ≪≫ across B D = across (A ≪≫ B) (C ≪≫ D) := by
    apply Iso.ext
    dsimp [across]
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]
  rw [law, law, r, s]

theorem rel_id (i : x ≅ y) : Rel (Iso.refl _) (Iso.refl _) i i := by
  simp [Rel]

theorem rel_assoc (i : x ≅ x') (j : u ≅ u') (k : w ≅ w') :
    Rel (α_ x u w) (α_ x' u' w') (across (across i j) k) (across i (across j k)) := by
  unfold Rel
  apply Iso.ext
  dsimp [across]
  bicategory
end ExchangeGrid

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
variable {B : Type} [Bicategory.{0,0} B] {a b c d e f : B}
  {x x' y y' : a ⟶ b} {h : x ≅ y} {k : x' ≅ y'} {i : x ≅ x'} {o : y ≅ y'}

theorem Rel.right {u v : b ⟶ c} (r : Rel h k i o) (p : u ≅ v) :
    Rel (whiskerRightIso h u) (whiskerRightIso k v) (across i p) (across o p) := by
  have w := r.mul (rel_id p)
  have aux (l : a ⟶ b) (m : b ⟶ c) (n : a ⟶ b) (j : l ≅ n) :
      across j (Iso.refl m) = whiskerRightIso j m := by apply Iso.ext; simp [across]
  simpa only [aux] using w

theorem Rel.left {u v : c ⟶ a} (r : Rel h k i o) (p : u ≅ v) :
    Rel (whiskerLeftIso u h) (whiskerLeftIso v k) (across p i) (across p o) := by
  have w := (rel_id p).mul r
  have aux (l : a ⟶ b) (m : c ⟶ a) (n : a ⟶ b) (j : l ≅ n) :
      across (Iso.refl m) j = whiskerLeftIso m j := by apply Iso.ext; simp [across]
  simpa only [aux] using w

variable {u u' : a ⟶ b} {v v' : b ⟶ c} {w w' : c ⟶ d}
  {s s' : b ⟶ e} {t t' : e ⟶ d} {z z' : d ⟶ f}
  {N : v ≫ w ≅ s ≫ t} {N' : v' ≫ w' ≅ s' ≫ t'}
  {V : v ≅ v'} {W : w ≅ w'} {S : s ≅ s'} {T : t ≅ t'}

theorem Rel.exchange (r : Rel N N' (across V W) (across S T)) (U : u ≅ u') (Z : z ≅ z') :
    Rel (exchange u z N) (exchange u' z' N')
      (across (across U V) (across W Z)) (across (across U S) (across T Z)) :=
  (rel_assoc U V (across W Z)).trans
    ((((rel_assoc V W Z).inv.trans ((r.right Z).trans (rel_assoc S T Z))).left U).trans
      (rel_assoc U S (across T Z)).inv)
end ExchangeGrid

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
variable {B : Type} [Bicategory.{0,0} B] {a b c d e f : B}
  {x x' y y' : a ⟶ b} {h : x ≅ y} {k : x' ≅ y'} {i : x ≅ x'} {o : y ≅ y'}

theorem across_trans {x y z : a ⟶ b} {l m n : b ⟶ c} (A : x ≅ y) (B : y ≅ z)
    (C : l ≅ m) (D : m ≅ n) :
    across A C ≪≫ across B D = across (A ≪≫ B) (C ≪≫ D) := by
  apply Iso.ext
  dsimp [across]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

@[simp] theorem across_id (x : a ⟶ b) (u : b ⟶ c) :
    across (Iso.refl x) (Iso.refl u) = Iso.refl _ := by apply Iso.ext; simp [across]

theorem across_refl (i : x ≅ x') (u : b ⟶ c) :
    across i (Iso.refl u) = whiskerRightIso i u := by apply Iso.ext; simp [across]

theorem refl_across (i : x ≅ x') (u : c ⟶ a) :
    across (Iso.refl u) i = whiskerLeftIso u i := by apply Iso.ext; simp [across]

variable {u u' : a ⟶ b} {v v' : b ⟶ c} {w w' : c ⟶ d}
  {s s' : b ⟶ e} {t t' : e ⟶ d} {z z' : d ⟶ f}
  {N : v ≫ w ≅ s ≫ t} {N' : v' ≫ w' ≅ s' ≫ t'}
  {V : v ≅ v'} {W : w ≅ w'} {S : s ≅ s'} {T : t ≅ t'}

variable {X : a ⟶ c} {Y Y₀ : e ⟶ f} {U₀ : a ⟶ e} (A : U₀ ≅ u ≫ s)
  (C : Y₀ ≅ Y) (J : X ≅ u ≫ v) (L : Y ≅ t ≫ z)

theorem join_rel (r : Rel N N' (across V W) (across S T)) (U : u ≅ u') (Z : z ≅ z') :
    Rel (across A C ≪≫ (separate u z N J L).symm)
      (exchange u' z' N'.symm)
      (across (A ≪≫ across U S) (C ≪≫ L ≪≫ across T Z))
      (across (J ≪≫ across U V) (across W Z)) := by
  have a := r.inv.exchange U Z
  unfold Rel at *
  have aux : (separate u z N J L).symm = across (Iso.refl _) L ≪≫
      exchange u z N.symm ≪≫ across J.symm (Iso.refl _) := by
    rw [refl_across, across_refl]
    apply Iso.ext
    dsimp [separate, exchange]
    bicategory
  rw [aux]
  simp only [Iso.trans_assoc, across_trans, Iso.symm_self_id_assoc, Iso.refl_trans, a]
  rw [← Iso.trans_assoc, across_trans, ← Iso.trans_assoc, across_trans]
  simp
end ExchangeGrid

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  (F : Pseudofunctor A B)
  {a b c d e f : A} {x x' : a ⟶ b} {y y' : b ⟶ c} {z z' : c ⟶ d}
  (i : x ≅ x') (j : y ≅ y') (k : z ≅ z')

theorem across_map : F.map₂Iso (across i j) ≪≫ F.mapComp _ _ =
    F.mapComp _ _ ≪≫ across (F.map₂Iso i) (F.map₂Iso j) := by
  apply Iso.ext
  simp [across, Category.assoc]

theorem Rel.map {s s' : a ⟶ b} {f : x ≅ s} {g : x' ≅ s'} {l : s ≅ s'}
    (h : Rel f g i l) : Rel (F.map₂Iso f) (F.map₂Iso g) (F.map₂Iso i) (F.map₂Iso l) := by
  unfold Rel at *
  have w := congrArg (fun m => F.map₂Iso m) h
  simpa [Iso.ext_iff] using w

theorem map_exchange {v : b ⟶ e} {w : e ⟶ d} (m : y ≫ z ≅ v ≫ w) :
    Rel (F.map₂Iso m) (mapSquare F m) (F.mapComp _ _) (F.mapComp _ _) := by
  unfold Rel
  apply Iso.ext
  simp [mapSquare]

theorem nat_rel {P Q : Pseudofunctor A B} (η : P ⟶ Q) (x : a ⟶ b) (y : b ⟶ c) :
    Rel (η.naturality (x ≫ y)) (pasteSquare (η.naturality x) (η.naturality y))
      (across (P.mapComp x y) (Iso.refl _)) (across (Iso.refl _) (Q.mapComp x y)) := by
  unfold Rel
  rw [across_refl, refl_across]
  apply Iso.ext
  simp [pasteSquare, η.naturality_comp_hom, Category.assoc]
end ExchangeGrid

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  (F : Pseudofunctor A B)
  {a b c d e f : A} {x x' : a ⟶ b} {y y' : b ⟶ c} {z z' : c ⟶ d}
  (i : x ≅ x') (j : y ≅ y') (k : z ≅ z')

theorem expand_rel {Y : b ⟶ d} (p : Y ≅ y ≫ z) (i : x ≅ x') (j : y ≅ y') (k : z ≅ z') :
    Rel (TripleSquare.flatten (u := x) p) (α_ x' y' z').symm
      (across i (p ≪≫ across j k)) (across (across i j) k) := by
  have h := (rel_assoc i j k).inv
  unfold Rel at *
  unfold TripleSquare.flatten
  rw [Iso.trans_assoc, h, ← Iso.trans_assoc, ← refl_across, across_trans, Iso.refl_trans]

theorem mapped_expand {Y : b ⟶ d} (p : Y ≅ y ≫ z) (x : a ⟶ b) :
    Rel (F.map₂Iso (TripleSquare.flatten (u := x) p))
      (α_ (F.map x) (F.map y) (F.map z)).symm
      (F.mapComp x Y ≪≫ across (Iso.refl _) (F.map₂Iso p ≪≫ F.mapComp _ _))
      (F.mapComp (x ≫ y) z ≪≫ across (F.mapComp _ _) (Iso.refl _)) := by
  unfold Rel
  rw [refl_across, across_refl]
  apply Iso.ext
  simp [TripleSquare.flatten, Category.assoc, F.map₂_iso_inv]

end ExchangeGrid

namespace ExchangeGrid
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {B C : Type} [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (F : Pseudofunctor B C)
  {a b c d e f : B} {u : a ⟶ b} {v : b ⟶ c} {w : c ⟶ d}
  {s : b ⟶ e} {t : e ⟶ d} {z : d ⟶ f}
  {N : v ≫ w ≅ s ≫ t}

theorem exchange_map (N : v ≫ w ≅ s ≫ t) (u : a ⟶ b) (z : d ⟶ f) :
    Rel (F.map₂Iso (exchange u z N.symm)) (exchange (F.map u) (F.map z) (mapSquare F N).symm)
      (F.mapComp _ _ ≪≫ across (F.mapComp _ _) (F.mapComp _ _))
      (F.mapComp _ _ ≪≫ across (F.mapComp _ _) (F.mapComp _ _)) := by
  unfold Rel
  apply Iso.ext
  simp [exchange, mapSquare, across, Category.assoc, F.map₂_iso_inv]
end ExchangeGrid

end SquareKit.FiniteOverlap
