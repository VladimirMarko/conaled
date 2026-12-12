import SquareKit.Internal.Cubical.SmoothLocalBridge

/-! Localization fixes local displays, including the terminal family.
Products are compared over the common parameter. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u
variable {A B W V : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ W}

def LocalOperations.trees {F : Composition p} (hF : F.Lawful) : LocalOperations (baseMap p) :=
  ⟨_, Composition.onTrees_lawful _ hF, treePatching p⟩

def LocalOperations.identity (W : Ordinary.{u}) : LocalOperations (𝟙 W) where
  comp := ⟨fun L _ _ => L.atEnd true⟩
  lawful := {
    over := fun _ _ _ => Category.comp_id _
    full := fun {_} _ _ b {_ _} x h => (b.over x h _).symm
    uniform := fun _ _ _ _ => rfl }
  patch := {
    patch := fun _ w _ _ => w
    patch_over := fun _ _ _ _ => rfl
    patch_move := fun _ _ _ _ _ _ => rfl
    inverse := fun _ _ x _ => x
    inverse_over := fun _ _ _ _ => rfl
    zero := fun _ _ _ => rfl
    one := fun _ _ _ => rfl
    inverse_move := fun _ _ _ _ _ _ => rfl }

theorem LocalOperations.unit_inverse (P : LocalOperations p) :
    ∃ v : VerticalInverse p (baseMap p) (includeLeaf p), includeLeaf p ≫ v.inv = 𝟙 A := by
  have h : LocalLifting (𝟙 A) := by
    intro M q R F hF m l
    exact ⟨m, Category.id_comp _, l⟩
  obtain ⟨v, u, _, _⟩ := h.compare (LocalLifting.leaf p) P.patch (treePatching p) P.lawful
    (LocalOperations.trees P.lawful).lawful (Category.id_comp _) (leaf_over p)
  exact ⟨v, u⟩

namespace ProductReflection
variable (p : A ⟶ W) (q : B ⟶ W)
abbrev display := pullback.fst p q ≫ p
abbrev fst := mapTrees (show pullback.fst p q ≫ p = display p q ≫ 𝟙 _ from (Category.comp_id _).symm)
abbrev snd := mapTrees (show pullback.snd p q ≫ q = display p q ≫ 𝟙 _ from
  pullback.condition.symm.trans (Category.comp_id _).symm)
abbrev pair := pullback.map p q (baseMap p) (baseMap q) (includeLeaf p) (includeLeaf q) (𝟙 _)
  ((Category.comp_id _).trans (leaf_over p).symm) ((Category.comp_id _).trans (leaf_over q).symm)

def compare := pullback.lift (fst p q) (snd p q)
  (show fst p q ≫ baseMap p = snd p q ≫ baseMap q from rfl)

theorem compare_over : compare p q ≫ display (baseMap p) (baseMap q) = baseMap (display p q) := by
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ baseMap p)
    (pullback.lift_fst _ _ _)).trans ((mapTrees_base _).trans (Category.comp_id _)))

theorem compare_leaf : includeLeaf (display p q) ≫ compare p q = pair p q := by
  apply pullback.hom_ext <;> simp [compare, pair, fst, snd, mapTrees_leaf]

variable {p q} {F : Composition p} {G : Composition q} (hF : F.Lawful) (hG : G.Lawful)

include hF hG in
theorem pair_lifting : LocalLifting (pair p q) := by
  let x := pullback.map p q (baseMap p) q (includeLeaf p) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (leaf_over p).symm) (by simp)
  let y := pullback.map (baseMap p) q (baseMap p) (baseMap q) (𝟙 _) (includeLeaf q) (𝟙 _)
    (by simp) ((Category.comp_id _).trans (leaf_over q).symm)
  have e : IsPullback x (pullback.fst p q) (pullback.fst (baseMap p) q) (includeLeaf p) := by
    apply IsPullback.of_right _ (by simp [x]) (IsPullback.of_hasPullback (baseMap p) q).flip
    simpa [x, leaf_over] using (IsPullback.of_hasPullback p q).flip
  have d : IsPullback y (pullback.snd (baseMap p) q) (pullback.snd (baseMap p) (baseMap q))
      (includeLeaf q) := by
    apply IsPullback.of_right _ (by simp [y]) (IsPullback.of_hasPullback (baseMap p) (baseMap q))
    simpa [y, leaf_over] using IsPullback.of_hasPullback (baseMap p) q
  have l : LocalLifting x := LocalLifting.base_change (LocalLifting.leaf p) e
    (Composition.pull_lawful hG (IsPullback.of_hasPullback (baseMap p) q).flip)
  have r : LocalLifting y := LocalLifting.base_change (LocalLifting.leaf q) d (Composition.pull_lawful
    (Composition.onTrees_lawful _ hF) (IsPullback.of_hasPullback (baseMap p) (baseMap q)))
  have t : pair p q = x ≫ y := by apply pullback.hom_ext <;> simp [pair, x, y]
  rw [t]
  exact fun {_ _} => LocalLifting.comp l r

def operations (P : LocalOperations p) (Q : LocalOperations q) : LocalOperations (display p q) :=
  P.sum (Q.pull (IsPullback.of_hasPullback p q).flip)

include hF hG in
theorem equivalence :
    ∃ v : VerticalInverse (baseMap (display p q)) (display (baseMap p) (baseMap q)) (compare p q),
      pair p q ≫ v.inv = includeLeaf (display p q) ∧
        v.left.reindex (includeLeaf (display p q)) = Line.const (includeLeaf (display p q)) ∧
        v.right.reindex (pair p q) = Line.const (pair p q) := by
  let P := LocalOperations.trees (Composition.total_lawful
    (Composition.pull_lawful hG (IsPullback.of_hasPullback p q).flip) hF)
  let Q := operations (LocalOperations.trees hF) (LocalOperations.trees hG)
  exact LocalLifting.compare (LocalLifting.leaf _) (pair_lifting hF hG) P.patch Q.patch P.lawful Q.lawful
    (compare_leaf p q) (compare_over p q)
end ProductReflection
end SquareKit.Cubical.SmoothModes
