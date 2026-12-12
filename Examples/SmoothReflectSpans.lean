import SquareKit.Internal.Cubical.SmoothReflectSpans
import Examples.SmoothFlatNerve

/-! Recover the actual nerve line after localizing the based loop span. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothReflectSpans
open CategoryTheory Limits SquareKit.Cubical SmoothModes IndexedTree SmoothFlatNerve
open CartesianHigherSeparation (Two nontrivial)
abbrev h := section_ends false
abbrev d := Span.ends h h
abbrev t := Span.reflected h h
abbrev diagonalPoint : unitContext ⟶ pullback (𝟙 unitContext) (𝟙 unitContext) :=
  pullback.lift (𝟙 unitContext) (𝟙 unitContext) rfl

theorem recover_loop (g : Two) :
    ∃ (m : trees (Span.total h h) ⟶ t.total)
      (v : VerticalInverse p (baseMap p) (includeLeaf p)),
      Nonempty (VerticalInverse (baseMap (Span.total h h))
        (Span.total (Span.reflect_over h) (Span.reflect_over h)) m) ∧
      m ≫ t.display = Span.projections h h ∧
      t.line (includeLeaf (Span.total h h) ≫ m) = (d.line (𝟙 _)).post (includeLeaf p) ∧
      includeLeaf p ≫ v.inv = 𝟙 _ ∧
      ∀ k : Two, ∃ z : unitContext ⟶ d.total,
      z ≫ d.display = diagonalPoint ∧ d.line z = (loop k).post send ∧
      (t.line (z ≫ includeLeaf (Span.total h h) ≫ m)).post v.inv = (loop k).post send := by
  let U := LocalOperations.identity unitContext
  let P : LocalOperations p := ⟨_, filled g, patch⟩
  obtain ⟨m, e, proj, a⟩ := Span.equivalence h h U.lawful U.lawful P.lawful
  obtain ⟨v, b⟩ := P.unit_inverse
  refine ⟨m, v, e, proj, a, b, ?_⟩
  intro k
  obtain ⟨z, x, y⟩ := d.line_exists diagonalPoint ((loop k).post send) (fun _ _ => rfl) (by
    intro j
    change (loop k).atEnd j ≫ send = _
    rw [loop_end]
    cases j <;> simp [diagonalPoint, ← Category.assoc, ends])
  refine ⟨z, x, y, ?_⟩
  rw [Vertical.Along.line_pre, a]
  change (d.line z).post (includeLeaf p ≫ v.inv) = _
  rw [b, y]
  rfl

example := (recover_loop 1).choose_spec.choose_spec.2.2.2.2 nontrivial
end Examples.SmoothReflectSpans
