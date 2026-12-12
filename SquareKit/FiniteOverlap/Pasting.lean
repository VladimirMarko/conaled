import SquareKit.FiniteOverlap.CompositionComponents

/-! Cancellation and pasting of comparison squares. -/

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

theorem stack_iff (e : Bicategory.Equivalence b₁ c₁) (he : e.hom = t)
    (k : χ₁ ▷ t ≫ rp.hom = rd.hom ≫ s ◁ χ₂) :
    χ₀ ▷ (v ≫ t) ≫ (stackSquare qp rp).hom =
      (stackSquare qd rd).hom ≫ (u ≫ s) ◁ χ₂ ↔
    χ₀ ▷ v ≫ qp.hom = qd.hom ≫ u ◁ χ₁ := by
  refine ⟨?_, fun h => stackSquare_coherence _ _ _ _ _ _ _ h k⟩
  subst t
  intro w
  dsimp [stackSquare] at w
  simp only [comp_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc] at w
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← whiskerLeft_comp_assoc, ← k, whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc] at w
  apply (HomWhiskering.right a₀ e.hom).map_injective
  simp only [cancel_epi, cancel_mono] at w
  exact w
end SquareCoherence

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

theorem adjust_iff {u' : a₀ ⟶ b₀} {v' : a₁ ⟶ b₁} (l : u' ≅ u) (r : v' ≅ v) :
    χ₀ ▷ v' ≫ (adjustSquare qp l r).hom =
      (adjustSquare qd l r).hom ≫ u' ◁ χ₁ ↔
    χ₀ ▷ v ≫ qp.hom = qd.hom ≫ u ◁ χ₁ := by
  dsimp [adjustSquare]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ← whisker_exchange, ← Category.assoc qd.hom, ← Category.assoc (χ₀ ▷ v)]
  simp only [cancel_epi, cancel_mono]

variable {C : Type} [Bicategory.{0,0} C] (F : Pseudofunctor B C)
theorem mapped :
    F.map₂ χ₀ ▷ F.map v ≫ (mapSquare F qp).hom =
      (mapSquare F qd).hom ≫ F.map u ◁ F.map₂ χ₁ ↔
    F.map₂ (χ₀ ▷ v ≫ qp.hom) = F.map₂ (qd.hom ≫ u ◁ χ₁) := by
  dsimp [mapSquare]
  simp [Category.assoc]
  rw [← cancel_epi (F.mapComp d₀ v).hom, ← cancel_mono (F.mapComp u p₁).inv]
  simp only [Category.assoc, Category.comp_id, Iso.hom_inv_id_assoc,
    Iso.hom_inv_id]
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

theorem map_paste : mapSquare F (pasteSquare q₁ q₂) =
    whiskerRightIso (F.mapComp h₁ h₂) _ ≪≫
      pasteSquare (mapSquare F q₁) (mapSquare F q₂) ≪≫
        whiskerLeftIso _ (F.mapComp k₁ k₂).symm := by
  apply Iso.ext
  dsimp [mapSquare, pasteSquare]
  simp [F.map₂_iso_inv, Category.assoc, -inv_whiskerLeft]
  simp only [inv_whiskerLeft, IsIso.Iso.inv_inv]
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

variable {c₀ c₁ c₂ : C}
  {l₁ : c₀ ⟶ c₁} {l₂ : c₁ ⟶ c₂}
  {s : F.obj b₀ ⟶ c₀} {t : F.obj b₁ ⟶ c₁} {z : F.obj b₂ ⟶ c₂}
  (r₁ : F.map k₁ ≫ t ≅ s ≫ l₁) (r₂ : F.map k₂ ≫ z ≅ t ≫ l₂)
def liftSquare : F.map h₁ ≫ (F.map v ≫ t) ≅ (F.map u ≫ s) ≫ l₁ :=
  stackSquare (mapSquare F q₁) r₁

def route : F.map (k₁ ≫ k₂) ≫ z ≅ s ≫ (l₁ ≫ l₂) :=
  whiskerRightIso (F.mapComp k₁ k₂) _ ≪≫ pasteSquare r₁ r₂

theorem lift_paste :
    liftSquare F (pasteSquare q₁ q₂) (route F r₁ r₂) =
      whiskerRightIso (F.mapComp h₁ h₂) _ ≪≫
        pasteSquare (liftSquare F q₁ r₁) (liftSquare F q₂ r₂) := by
  unfold liftSquare route
  rw [map_paste, ← pasteSquare_stackSquare]
  apply Iso.ext
  dsimp [stackSquare]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [associator_inv_naturality_left_assoc, associator_naturality_middle_assoc]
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

variable {c₀ c₁ c₂ : C}
  {l₁ : c₀ ⟶ c₁} {l₂ : c₁ ⟶ c₂}
  {s : F.obj b₀ ⟶ c₀} {t : F.obj b₁ ⟶ c₁} {z : F.obj b₂ ⟶ c₂}
  (r₁ : F.map k₁ ≫ t ≅ s ≫ l₁) (r₂ : F.map k₂ ≫ z ≅ t ≫ l₂)

variable {A : Type} [Bicategory.{0,0} A] (G : Pseudofunctor A B)
  {x y z' : A} {f : x ⟶ y} {g : y ⟶ z'}
  {a : G.obj x ⟶ b₀} {b : G.obj y ⟶ b₁} {c : G.obj z' ⟶ b₂}
  (p₁ : G.map f ≫ b ≅ a ≫ k₁) (p₂ : G.map g ≫ c ≅ b ≫ k₂)

theorem lift_route :
    liftSquare F (route G p₁ p₂) (route F r₁ r₂) =
      route (G.comp F) (liftSquare F p₁ r₁) (liftSquare F p₂ r₂) := by
  have e := lift_paste F p₁ p₂ r₁ r₂
  unfold route at *
  have eh := congrArg Iso.hom e
  rw [Iso.trans_hom, whiskerRightIso_hom] at eh
  apply Iso.ext
  dsimp [Pseudofunctor.comp]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← eh]
  dsimp [liftSquare, stackSquare, mapSquare]
  simp [Category.assoc]
end SquareCoherence

namespace TripleSquare
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d e f g h i j i' β : B}
  {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ d} {s : d ⟶ c}
  {z : c ⟶ j} {u : a ⟶ e} {v : e ⟶ f} {w : f ⟶ g}
  {t : b ⟶ h} {k : h ⟶ i'} {l : d ⟶ i}
  {m : f ⟶ h} {n : i ⟶ j} {o : g ⟶ i} {y : g ⟶ j}
  {m' : g ⟶ i'} {n' : i' ⟶ j}
  {X : e ⟶ β} {Y : d ⟶ β} {Z : β ⟶ i} {P : e ⟶ g}
  (A : p ≫ t ≅ u ≫ v ≫ m) (C : q ≫ z ≅ t ≫ k ≫ n')
  (N : m ≫ k ≅ w ≫ m') (D : r ≫ Y ≅ u ≫ X)
  (E : s ≫ z ≅ Y ≫ Z ≫ n) (L : X ≫ Z ≅ P ≫ o)
  (J : P ≅ v ≫ w) (W : m' ≫ n' ≅ o ≫ n)

def flatten : u ≫ P ≅ (u ≫ v) ≫ w := whiskerLeftIso u J ≪≫ (α_ _ _ _).symm
def output : (u ≫ P) ≫ (o ≫ n) ≅ u ≫ v ≫ w ≫ o ≫ n :=
  (α_ _ _ _) ≪≫ whiskerLeftIso u (whiskerRightIso J _ ≪≫ (α_ _ _ _))
def first := adjustSquare (stackSquare (A ≪≫ (α_ _ _ _).symm) N)
  (flatten (u := u) J) (Iso.refl _)
def left := pasteSquare (first A N J) (C ≪≫ (α_ _ _ _).symm)

theorem left_eq : left A C N J ≪≫ whiskerLeftIso _ W ≪≫ output (u := u) J =
    ((α_ _ _ _) ≪≫ whiskerLeftIso _ C ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso A _) ≪≫
      (α_ _ _ _) ≪≫ whiskerLeftIso _ ((α_ _ _ _) ≪≫ whiskerLeftIso _ (
        (α_ _ _ _).symm ≪≫ whiskerRightIso N _ ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso _ W)) := by
  have aux := pasteSquare_adjustSquare (stackSquare (A ≪≫ (α_ _ _ _).symm) N)
    (C ≪≫ (α_ _ _ _).symm) (flatten (u := u) J) (Iso.refl _) (Iso.refl _)
  have idadj : adjustSquare (C ≪≫ (α_ _ _ _).symm) (Iso.refl _) (Iso.refl _) =
      C ≪≫ (α_ _ _ _).symm := by apply Iso.ext; simp [adjustSquare]
  rw [idadj] at aux
  unfold left first
  rw [aux]
  apply Iso.ext
  dsimp [left, first, flatten, output, adjustSquare, stackSquare, pasteSquare]
  simp only [Category.assoc, comp_whiskerRight, whiskerLeft_comp]
  rw [← whisker_exchange_assoc, associator_naturality_middle_assoc]
  simp only [← whiskerLeft_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  bicategory
end TripleSquare

namespace TripleSquare
open CategoryTheory Bicategory SquareKit FiniteHigherCell SquareCoherence
open scoped Pseudofunctor.StrongTrans
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d e f g h i j i' β : B}
  {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ d} {s : d ⟶ c}
  {z : c ⟶ j} {u : a ⟶ e} {v : e ⟶ f} {w : f ⟶ g}
  {t : b ⟶ h} {k : h ⟶ i'} {l : d ⟶ i}
  {m : f ⟶ h} {n : i ⟶ j} {o : g ⟶ i} {y : g ⟶ j}
  {m' : g ⟶ i'} {n' : i' ⟶ j}
  {X : e ⟶ β} {Y : d ⟶ β} {Z : β ⟶ i} {P : e ⟶ g}
  (A : p ≫ t ≅ u ≫ v ≫ m) (C : q ≫ z ≅ t ≫ k ≫ n')
  (N : m ≫ k ≅ w ≫ m') (D : r ≫ Y ≅ u ≫ X)
  (E : s ≫ z ≅ Y ≫ Z ≫ n) (L : X ≫ Z ≅ P ≫ o)
  (J : P ≅ v ≫ w) (W : m' ≫ n' ≅ o ≫ n)

def right := pasteSquare (stackSquare D L) (E ≪≫ (α_ _ _ _).symm)

theorem right_eq : right D E L ≪≫ output (u := u) (o := o) (n := n) J =
    (α_ _ _ _) ≪≫ whiskerLeftIso _ E ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso D _ ≪≫ (α_ _ _ _) ≪≫
        whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (L ≪≫ whiskerRightIso J o ≪≫ (α_ _ _ _)) _ ≪≫
          (α_ _ _ _) ≪≫ whiskerLeftIso _ (α_ _ _ _)) := by
  apply Iso.ext
  dsimp [right, output, stackSquare, pasteSquare]
  bicategory

variable {C' : Type} [Bicategory.{0,0} C'] (F : Pseudofunctor B C')
theorem mapped_pair : mapSquare F A ≪≫ whiskerLeftIso _ (F.mapComp v m) =
    mapSquare F (A ≪≫ (α_ _ _ _).symm) ≪≫
      whiskerRightIso (F.mapComp u v) _ ≪≫ (α_ _ _ _) := by
  apply Iso.ext
  dsimp [mapSquare]
  simp [Category.assoc, F.map₂_iso_inv]
end TripleSquare

namespace SquareCoherence
open CategoryTheory Bicategory SquareKit FiniteHigherCell
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  (F : Pseudofunctor A B)
  {a b c d : A} {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ d} {s : d ⟶ c}
  {x y : B} {u : F.obj a ⟶ x} {v : F.obj c ⟶ y}
  {f g : x ⟶ y} (M : p ≫ q ≅ r ≫ s) (N : f ≅ g)
  (L : (F.map p ≫ F.map q) ≫ v ≅ u ≫ f)
  (R : (F.map r ≫ F.map s) ≫ v ≅ u ≫ g)

theorem routes_iff :
    L ≪≫ whiskerLeftIso u N = whiskerRightIso (mapSquare F M) v ≪≫ R ↔
    F.map₂ M.hom ▷ v ≫ (whiskerRightIso (F.mapComp r s) v ≪≫ R).hom =
      (whiskerRightIso (F.mapComp p q) v ≪≫ L).hom ≫ u ◁ N.hom := by
  rw [Iso.ext_iff]
  dsimp [mapSquare]
  rw [← cancel_epi ((F.mapComp p q).hom ▷ v)]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
  exact eq_comm
end SquareCoherence

end SquareKit.FiniteOverlap
