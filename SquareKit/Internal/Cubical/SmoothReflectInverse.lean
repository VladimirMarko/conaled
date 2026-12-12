import SquareKit.Internal.Cubical.SmoothEquivCorrection
import SquareKit.Internal.Cubical.SmoothLocalLifting

/-! Reflect the source of a vertical equivalence when its target
has a chosen patch. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u
variable {A M W : Ordinary.{u}} {p : M ⟶ W} {q : A ⟶ W}

theorem IndexedTree.extend_vertical (R : Patching (Projection.ofMap p))
    {F : Composition p} (hF : F.Lawful)
    {f g : trees q ⟶ M} (hf : f ≫ p = baseMap q) (hg : g ≫ p = baseMap q)
    (L : Line A M) (hL : L.Above p (Line.const q))
    (s : L.atEnd false = includeLeaf q ≫ f) (t : L.atEnd true = includeLeaf q ≫ g) :
    ∃ K : Line (trees q) M, K.Above p (Line.const (baseMap q)) ∧ K.atEnd false = f ∧
      K.atEnd true = g ∧ K.reindex (includeLeaf q) = L :=
  LocalLifting.line (LocalLifting.leaf q) R hF hf hg L (by rw [leaf_over]; exact hL) s t

namespace VerticalInverse
variable {f : A ⟶ M} (v : VerticalInverse q p f)
    (R : Patching (Projection.ofMap p)) {F : Composition p} (hF : F.Lawful)
    {G : Composition q} (hG : G.Lawful)

def fold (hF : F.Lawful) :=
  (algebraOfPatch R f v.over (Composition.homogeneous_lawful hF)).foldMap

theorem fold_leaf : includeLeaf q ≫ v.fold R hF = f := rfl

theorem fold_over : v.fold R hF ≫ p = baseMap q :=
  Algebra.foldMap_over _

include hG in
theorem fold_left :
    ∃ K : Line (trees q) (trees q), K.Above (baseMap q) (Line.const (baseMap q)) ∧
      K.atEnd false = v.fold R hF ≫ v.inv ≫ includeLeaf q ∧ K.atEnd true = 𝟙 _ ∧
      K.reindex (includeLeaf q) = v.left.post (includeLeaf q) := by
  apply extend_vertical (treePatching q) (Composition.onTrees_lawful _ hG)
  · rw [Category.assoc, Category.assoc, leaf_over, v.inv_over, v.fold_over]
  · exact Category.id_comp _
  · intro X I x r
    exact (congrArg (fun m => atLabel m (v.left.val x r)) (leaf_over q)).trans (v.left_over x r)
  · change v.left.atEnd false ≫ includeLeaf q = _
    rw [v.left_start, Category.assoc, ← Category.assoc (includeLeaf q), v.fold_leaf]
  · change v.left.atEnd true ≫ includeLeaf q = _
    rw [v.left_finish, Category.id_comp, Category.comp_id]

def reflect (hF : F.Lawful) (hG : G.Lawful) : VerticalInverse (baseMap q) p (v.fold R hF) where
  over := v.fold_over R hF
  inv := v.inv ≫ includeLeaf q
  inv_over := by rw [Category.assoc, leaf_over, v.inv_over]
  left := (v.fold_left R hF hG).choose
  left_over := (v.fold_left R hF hG).choose_spec.1
  left_start := (v.fold_left R hF hG).choose_spec.2.1
  left_finish := (v.fold_left R hF hG).choose_spec.2.2.1
  right := v.right
  right_over := v.right_over
  right_start := by rw [Category.assoc, v.fold_leaf, v.right_start]
  right_finish := v.right_finish

end VerticalInverse
end SquareKit.Cubical.SmoothModes
