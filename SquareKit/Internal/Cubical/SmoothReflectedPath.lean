import SquareKit.Internal.Cubical.SmoothTotalComparison
import SquareKit.Internal.Cubical.SmoothPathRecognition

/-! Extend the contraction of the based path space, keeping the
projection on leaves. Its projection classifies the comparison. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u v
variable {X W P : Ordinary.{u}} {p : X ⟶ W}
namespace Vertical.Along
variable {b : P ⟶ W} {a : Bool → (P ⟶ X)} (e : Along p b a)
theorem small (hp : SmallFibers.{u, v} p) : SmallFibers.{u, v} e.display :=
  small_fibers (SmallFibers.pull hp (IsPullback.of_hasPullback p b))
end Vertical.Along

end SquareKit.Cubical.SmoothModes

namespace SquareKit.Cubical.SmoothModes.Based
open CategoryTheory Limits IndexedTree Mixed
universe u
variable {X W : Ordinary.{u+1}} {p : X ⟶ W} {y : W ⟶ X} (hy : y ≫ p = 𝟙 W)
    {F : Composition p} (hF : F.Lawful)
    (d : Mixed.Extension (includeLeaf p) (baseMap (display hy)))

include hy in
theorem lifted : (y ≫ includeLeaf p) ≫ baseMap p = 𝟙 W := by
  rw [Category.assoc, leaf_over, hy]

abbrev point := center hy ≫ d.both
abbrev total := d.display ≫ baseMap p

theorem point_base : point hy d ≫ d.display = y ≫ includeLeaf p := by
  rw [point, Category.assoc, d.both_over, ← Category.assoc, center_over]

theorem point_over : point hy d ≫ total hy d = 𝟙 W := by
  rw [total, ← Category.assoc, point_base, lifted hy]

theorem both_base : d.both ≫ total hy d = base hy := by
  rw [total, ← Category.assoc, d.both_over, Category.assoc, leaf_over]

include hF in
theorem contract_total :
    ∃ H : Line d.space d.space, H.Above (total hy d) (Line.const (total hy d)) ∧
      H.atEnd false = 𝟙 _ ∧ H.atEnd true = total hy d ≫ point hy d ∧
      (H.reindex d.both).post d.display = (path hy).post (includeLeaf p) := by
  obtain ⟨K, k, k₀, k₁⟩ := contraction hy
  have a : (K.post d.both).Above (total hy d) (Line.const (d.both ≫ total hy d)) := by
    rw [both_base]
    intro X I x r
    exact (congrArg (fun m => atLabel m (K.val x r)) (both_base hy d)).trans
      ((congrArg (atLabel p) (k x r)).trans (above hy x r))
  have b : (K.post d.both).atEnd false = d.both ≫ 𝟙 _ := by
    change K.atEnd false ≫ d.both = _
    rw [k₀, Category.id_comp, Category.comp_id]
  have c : (K.post d.both).atEnd true = d.both ≫ total hy d ≫ point hy d := by
    change K.atEnd true ≫ d.both = _
    rw [k₁, ← Category.assoc d.both, both_base, Category.assoc]
  obtain ⟨H, g, s, t, r⟩ := LocalLifting.line d.both_lifting d.totalPatch (d.totalLaw hF)
    (Category.id_comp _) (by rw [Category.assoc, point_over, Category.comp_id]) _ a b c
  refine ⟨H, g, s, t, ?_⟩
  rw [r]
  apply Line.ext
  intro X I x j
  exact (congrArg (fun m => atLabel m (K.val x j)) d.both_over).trans
    (congrArg (atLabel (includeLeaf p)) (k x j))

include hF in
theorem comparison :
    ∃ f : d.space ⟶ paths (lifted hy), f ≫ display (lifted hy) = d.display ∧
      point hy d ≫ f = center (lifted hy) ∧
      (family (lifted hy)).line (d.both ≫ f) = (path hy).post (includeLeaf p) ∧
      Nonempty (VerticalInverse d.display (display (lifted hy)) f) := by
  obtain ⟨H, g, s, t, r⟩ := contract_total hy hF d
  obtain ⟨f, l, k⟩ := (family (lifted hy)).line_exists d.display (H.post d.display) g (by
    intro i
    cases i
    · change H.atEnd false ≫ d.display = d.display ≫ 𝟙 _
      rw [s, Category.id_comp, Category.comp_id]
    · change H.atEnd true ≫ d.display = d.display ≫ baseMap p ≫ y ≫ includeLeaf p
      rw [t, Category.assoc, point_base, total, Category.assoc])
  have j : (family (lifted hy)).line (d.both ≫ f) = (path hy).post (includeLeaf p) := by
    rw [Vertical.Along.line_pre, k]
    exact r
  have c : point hy d ≫ f = center (lifted hy) := by
    apply (family (lifted hy)).line_ext
    · rw [Category.assoc, l, point_base, center_over]
    · rw [point, Category.assoc, Vertical.Along.line_pre, j, center_line]
      exact congrArg (fun L => Line.post L (includeLeaf p)) (center_line hy)
  refine ⟨f, l, c, j, recognize (lifted hy) (Composition.onTrees_lawful _ hF) d.filled l c H ?_ s t⟩
  have a : (path (lifted hy)).reindex f = H.post d.display := k
  rw [a]
  intro X I x i
  rfl

end SquareKit.Cubical.SmoothModes.Based
