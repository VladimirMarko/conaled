import SquareKit.Internal.Cubical.SmoothLocalExtension
import SquareKit.Internal.Cubical.SmoothReflectDisplay

/-! The total of the extended family is equivalent to the reflected
total over W. Only the forward map is required to lie over relabeling. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Extension
open CategoryTheory Limits IndexedTree Decoding PatchCode
universe u
variable {Y X W : Ordinary.{u+1}} {q : Y ⟶ X} {p : X ⟶ W}
    (d : Extension (includeLeaf p) (baseMap q))
    {F : Composition p} {G : Composition q} (hF : F.Lawful) (hG : G.Lawful)

abbrev totalPatch := (treePatching p).total d.patch d.filled
abbrev totalLaw (hF : F.Lawful) := Composition.total_lawful d.filled (Composition.onTrees_lawful _ hF)
def forward := d.forward_exists.choose
theorem forward_leaf : includeLeaf (q ≫ p) ≫ d.forward = d.both := d.forward_exists.choose_spec.1
theorem forward_base : d.forward ≫ d.display = relabel p q := d.forward_exists.choose_spec.2

theorem forward_over : d.forward ≫ d.display ≫ baseMap p = baseMap (q ≫ p) := by
  rw [← Category.assoc, d.forward_base]
  exact (mapTrees_base _).trans (Category.comp_id _)

include hF hG in
theorem comparison :
    ∃ v : VerticalInverse (baseMap (q ≫ p)) (d.display ≫ baseMap p) d.forward,
      d.both ≫ v.inv = includeLeaf (q ≫ p) ∧
      v.left.reindex (includeLeaf (q ≫ p)) = Line.const (includeLeaf (q ≫ p)) ∧
      v.right.reindex d.both = Line.const d.both :=
  LocalLifting.compare (LocalLifting.leaf _) d.both_lifting (treePatching _) d.totalPatch
    (Composition.onTrees_lawful _ (Composition.total_lawful hG hF)) (d.totalLaw hF)
    d.forward_leaf d.forward_over
end SquareKit.Cubical.SmoothModes.Mixed.Extension
