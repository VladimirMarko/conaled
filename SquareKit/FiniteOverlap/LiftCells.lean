import SquareKit.FiniteOverlap.LiftArrows

/-! Extension and uniqueness of modifications. -/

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

variable {u' : a₀ ⟶ b₀} {v' : a₁ ⟶ b₁} {w' : a₂ ⟶ b₂}
  (r₁ : h₁ ≫ v' ≅ u' ≫ k₁) (r₂ : h₂ ≫ w' ≅ v' ≫ k₂)
  (l : u ⟶ u') (m : v ⟶ v') (n : w ⟶ w')
  (a : q₁.hom ≫ l ▷ k₁ = h₁ ◁ m ≫ r₁.hom)
  (b : q₂.hom ≫ m ▷ k₂ = h₂ ◁ n ≫ r₂.hom)
  (p : (pasteSquare q₁ q₂).hom ≫ l ▷ (k₁ ≫ k₂) =
      (h₁ ≫ h₂) ◁ n ≫ (pasteSquare r₁ r₂).hom)

include a p in
theorem cancel_second (e : Bicategory.Equivalence a₀ a₁) (he : e.hom = h₁) :
    q₂.hom ≫ m ▷ k₂ = h₂ ◁ n ≫ r₂.hom := by
  subst h₁
  dsimp [pasteSquare] at p
  simp only [Category.assoc, comp_whiskerLeft, Iso.inv_hom_id_assoc] at p
  rw [← associator_naturality_left, ← Category.assoc (q₁.hom ▷ _),
    ← comp_whiskerRight, a, comp_whiskerRight, Category.assoc,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_comp_assoc] at p
  apply (HomWhiskering.left e.hom b₂).map_injective
  simp only [cancel_epi, cancel_mono] at p
  exact p

include b p in
theorem cancel_first (e : Bicategory.Equivalence b₁ b₂) (he : e.hom = k₂) :
    q₁.hom ≫ l ▷ k₁ = h₁ ◁ m ≫ r₁.hom := by
  subst k₂
  dsimp [pasteSquare] at p
  simp only [Category.assoc, comp_whiskerLeft, Iso.inv_hom_id_assoc] at p
  rw [← associator_naturality_left, ← Category.assoc (q₁.hom ▷ _),
    ← comp_whiskerRight, ← whiskerLeft_comp_assoc, ← b, whiskerLeft_comp_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc] at p
  apply (HomWhiskering.right a₀ e.hom).map_injective
  simp only [cancel_epi, cancel_mono] at p
  exact p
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

variable {u₁ : a ⟶ e} {v₁ : b ⟶ f} {w₁ : c ⟶ g} {z₁ : d ⟶ h}
  (A₁ : p ≫ v₁ ≅ u₁ ≫ p') (B₁ : q ≫ z₁ ≅ v₁ ≫ q')
  (C₁ : r ≫ w₁ ≅ u₁ ≫ r') (D₁ : s ≫ z₁ ≅ w₁ ≫ s')
  (i : u ⟶ u₁) (j : v ⟶ v₁) (k : w ⟶ w₁) (l : z ⟶ z₁)
theorem cube_cell (a : Cube A B C D M N) (b : Cube A₁ B₁ C₁ D₁ M N)
    (ha : A.hom ≫ i ▷ p' = p ◁ j ≫ A₁.hom)
    (hb : B.hom ≫ j ▷ q' = q ◁ l ≫ B₁.hom)
    (hd : D.hom ≫ k ▷ s' = s ◁ l ≫ D₁.hom)
    (e : Bicategory.Equivalence g h) (he : e.hom = s') :
    C.hom ≫ i ▷ r' = r ◁ k ≫ C₁.hom := by
  have a' := (change_iff _ M N _).mpr ((cube_iff _ _ _ _ _ _).mp a)
  have b' := (change_iff _ M N _).mpr ((cube_iff _ _ _ _ _ _).mp b)
  apply cancel_first C D C₁ D₁ i k l hd _ e he
  have t := paste_cell _ _ _ _ _ _ _ ha hb
  rw [a',b'] at t
  have u := change_cell _ _ _ _ M.symm N.symm t
  simpa [change, adjustSquare, Category.assoc] using u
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

variable {u' : a₀ ⟶ b₀} {v' : a₁ ⟶ b₁} {w' : a₂ ⟶ b₂}
  (r₁ : h₁ ≫ v' ≅ u' ≫ k₁) (r₂ : h₂ ≫ w' ≅ v' ≫ k₂)
  (l : u ⟶ u') (m : v ⟶ v') (n : w ⟶ w')
  (a : q₁.hom ≫ l ▷ k₁ = h₁ ◁ m ≫ r₁.hom)
  (b : q₂.hom ≫ m ▷ k₂ = h₂ ◁ n ≫ r₂.hom)
  (p : (pasteSquare q₁ q₂).hom ≫ l ▷ (k₁ ≫ k₂) =
      (h₁ ≫ h₂) ◁ n ≫ (pasteSquare r₁ r₂).hom)

theorem mapped_cell :
    (mapSquare F q₁).hom ≫ F.map₂ l ▷ F.map k₁ =
      F.map h₁ ◁ F.map₂ m ≫ (mapSquare F r₁).hom ↔
    F.map₂ (q₁.hom ≫ l ▷ k₁) = F.map₂ (h₁ ◁ m ≫ r₁.hom) := by
  dsimp [mapSquare]
  conv =>
    lhs
    rw [← cancel_epi (F.mapComp h₁ v).hom, ← cancel_mono (F.mapComp u' k₁).inv]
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
  {a b : IndexedMapping.Arrow H K} (m : ∀ i, a.obj i ⟶ b.obj i)
  {i j k : I} (h : i < j) (q : j < k)

def EdgeLaw :=
  (a.edge h).hom ≫ (preMod (S.restriction h) (m i) ▷ (K.edge h).hom) =
    ((H.edge h).hom ◁ postMod (T.restriction h) (m j)) ≫ (b.edge h).hom

theorem point (e : EdgeLaw m h) (x : S.fiber j) :
    (appIso (a.edge h) x).hom ≫ (m i).as.app ((S.restriction h).obj x) ▷ (K.edge h).hom.app x =
      (H.edge h).hom.app x ◁ (T.restriction h).map₂ ((m j).as.app x) ≫ (appIso (b.edge h) x).hom :=
  congrArg (fun t => t.as.app x) e

theorem nat_inv {U V : Type} [Bicategory.{0,0} U] [Bicategory.{0,0} V]
    {F G : Pseudofunctor U V} (a : F ⟶ G) {x y : U} {f g : x ⟶ y} (m : f ⟶ g) :
    (a.naturality f).inv ≫ F.map₂ m ▷ a.app y =
      a.app x ◁ G.map₂ m ≫ (a.naturality g).inv := by
  rw [← cancel_epi (a.naturality f).hom]
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, ← a.naturality_naturality m, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem cell_propagate (l : EdgeLaw m h) (d : EdgeLaw m (lt_trans h q)) (x : S.fiber k) :
    (T.restriction h).map₂ ((appIso (a.edge q) x).hom ≫
      (m j).as.app ((S.restriction q).obj x) ▷ (K.edge q).hom.app x) =
    (T.restriction h).map₂ ((H.edge q).hom.app x ◁ (T.restriction q).map₂ ((m k).as.app x) ≫
      (appIso (b.edge q) x).hom) := by
  have p := point m h l ((S.restriction q).obj x)
  have s := point m (lt_trans h q) d x
  have n := ((m i).as.naturality ((S.comparison h q).hom.app x)).symm
  let z := StrictRestrictionCone.appEquivalence (T.comparison h q) ((K.obj k).obj x)
  let f := StrictRestrictionCone.appEquivalence (H.edge h) ((S.restriction q).obj x)
  have aux := cube_cell _ _ _ _ _ _ _ _ _ _ _ _ (((T.restriction q).comp (T.restriction h)).map₂ ((m k).as.app x)) _ (law h q a x) (law h q b x) n s
    (nat_inv (T.comparison h q).hom ((m k).as.app x)) z (by rfl)
  exact (mapped_cell _ _ _ _ _).mp (cancel_second _ _ _ _ _ _ _ p aux f (by rfl))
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

variable {a b : IndexedMapping.Arrow H K} (m : (atomHom H K).obj a ⟶ (atomHom H K).obj b)

def specified (w : Wide i) : (test H K w).obj (a.obj i) ⟶ (test H K w).obj (b.obj i) :=
  fun p => ((a.edge (below w p)).hom ≫ (preMod (S.restriction (below w p)) (m p.val) ▷
    (K.edge (below w p)).hom)) ≫ (b.edge (below w p)).inv

def wideCell (w : Wide i) : a.obj i ⟶ b.obj i := by
  let := test_local (H := H) (K := K) hT w
  exact (test H K w).preimage (specified m w)

def components : ∀ i, a.obj i ⟶ b.obj i :=
  fill (V := fun i => a.obj i ⟶ b.obj i) m (fun _ w => wideCell hT m w)

theorem cell_atom {p : α} (e : ({p} : Finset α) < j) : EdgeLaw (components hT m) e := by
  have w := wide_of_gt e
  let := test_local (H := H) (K := K) hT w
  let y : j := ⟨p,e.le (Finset.mem_singleton_self p)⟩
  have eq := congrFun ((test H K w).map_preimage (specified m w)) y
  unfold EdgeLaw components
  rw [fill_single, fill_wide _ _ w]
  exact ((Iso.eq_comp_inv (b.edge e)).mp eq).symm

def liftCell : IndexedMapping.Cell a b where
  obj := components hT m
  edge {i j} h := by
    by_cases w : Wide i
    · ext x
      apply detect hT w
      intro p
      exact cell_propagate _ (below w p) h (cell_atom hT m _) (cell_atom hT m _) x
    · unfold Wide at w
      push Not at w
      obtain ⟨p,rfl⟩ := w
      exact cell_atom hT m h
end AtomicMapping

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

variable {a b : IndexedMapping.Arrow H K} (m : (atomHom H K).obj a ⟶ (atomHom H K).obj b)

theorem restrict_cell : (atomHom H K).map (liftCell hT m) = m :=
  funext (fun p => fill_single (V := fun i => a.obj i ⟶ b.obj i) m (fun _ w => wideCell hT m w) p)

include hT in
theorem determined (v w : IndexedMapping.Cell a b) (e : ∀ p : α, v.obj {p} = w.obj {p}) :
    v = w := by
  apply IndexedMapping.Cell.ext
  intro i
  by_cases hi : Wide i
  · let := test_local (H := H) (K := K) hT hi
    apply (test H K hi).map_injective
    funext p
    apply (cancel_mono (b.edge (below hi p)).hom).mp
    exact (v.edge (below hi p)).symm.trans (by rw [e p.val]; exact w.edge _)
  · unfold Wide at hi
    push Not at hi
    obtain ⟨p, rfl⟩ := hi
    exact e p

include hT in
theorem atom_local (H K : IndexedMapTriple.Map S T) : (atomHom H K).IsEquivalence where
  faithful := { map_injective := fun {_ _ v w} e => determined hT v w (congrFun e) }
  full := { map_surjective := fun n => ⟨liftCell hT n, restrict_cell hT n⟩ }
  essSurj := { mem_essImage := fun n => ⟨liftArrow hT n, ⟨eqToIso (restrict_lift hT n)⟩⟩ }

end AtomicMapping

end SquareKit.FiniteOverlap
