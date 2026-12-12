import SquareKit.Internal.Cubical.SmoothWideExtension
import SquareKit.Internal.Cubical.SmoothReflectProducts

/-! The chosen small replacement has the reflected total up to equivalence. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Wide
open CategoryTheory Limits IndexedTree Decoding
universe u v
variable {Y X W : Ordinary.{max (u+1) v}} {q : Y ⟶ X} {p : X ⟶ W}
    (h : SmallFibers.{max (u+1) v, u} q)
    {F : Composition p} {G : Composition q} (hF : F.Lawful) (hG : G.Lawful)

include h hF in
theorem reflect :
    ∃ (B : Ordinary.{max (u+1) v}) (r : B ⟶ trees p) (R : LocalOperations r)
      (_ : LocalCode R decoderOps.up.{u+1, v}) (l : trees q ⟶ B)
      (s : IsPullback l (baseMap q) r (includeLeaf p)) (f : trees (q ≫ p) ⟶ B)
      (w : VerticalInverse (baseMap (q ≫ p)) (r ≫ baseMap p) f),
      SmallFibers.{max (u+1) v, u} r ∧
      Composition.pull R.lawful s = G.onTrees hG ∧ R.patch.pull s = treePatching q ∧
      includeLeaf (q ≫ p) ≫ f = includeLeaf q ≫ l ∧
      f ≫ r = mapTrees (show q ≫ p = (q ≫ p) ≫ 𝟙 W from (Category.comp_id _).symm) ∧
      (includeLeaf q ≫ l) ≫ w.inv = includeLeaf (q ≫ p) ∧
      w.left.reindex (includeLeaf (q ≫ p)) = Line.const (includeLeaf (q ≫ p)) ∧
      w.right.reindex (includeLeaf q ≫ l) = Line.const (includeLeaf q ≫ l) := by
  obtain ⟨B, r, R, a, l, s, b, _, _, c, k⟩ := extend (SmallFibers.trees h)
    (LocalOperations.trees hG) (LocalLifting.leaf p)
  have t : (includeLeaf q ≫ l) ≫ r = q ≫ includeLeaf p := by
    rw [Category.assoc, s.w, ← Category.assoc, leaf_over]
  let e : q ≫ p = (q ≫ p) ≫ 𝟙 W := (Category.comp_id _).symm
  obtain ⟨f, x, y⟩ := LocalLifting.lift (LocalLifting.leaf (q ≫ p)) R.patch R.lawful
    (includeLeaf q ≫ l) (mapTrees e) (t.trans (mapTrees_leaf e).symm)
  have z : f ≫ r ≫ baseMap p = baseMap (q ≫ p) := by
    rw [← Category.assoc, y, mapTrees_base, Category.comp_id]
  let L := (LocalOperations.trees hF).sum R
  obtain ⟨w, u⟩ := LocalLifting.compare (LocalLifting.leaf _)
    (LocalLifting.comp (LocalLifting.leaf q) (LocalLifting.base_change (LocalLifting.leaf p) s R.lawful))
    (treePatching _) L.patch (Composition.onTrees_lawful _ (Composition.total_lawful hG hF))
    L.lawful x z
  exact ⟨B, r, R, a, l, s, f, w, b, c, k, x, y, u⟩
end SquareKit.Cubical.SmoothModes.Mixed.Wide
