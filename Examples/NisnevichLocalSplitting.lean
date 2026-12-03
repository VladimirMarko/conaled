import Applications.Geometry.Nisnevich.LocalSplitting
import Applications.Geometry.Nisnevich.Quadratic

/-! Generic-component splitting and the closed-point obstruction. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Examples.NisnevichLocalSplitting
open AlgebraicGeometry.Nisnevich.Quadratic

/-- The quadratic leg splits over its selected closed fiber. -/
lemma quadratic_closed_fiber_lift :
    ∃ s : Spec (.of ℚ) ⟶ V, s ≫ leg = onePoint := by
  refine ⟨fiberIso.inv ≫ pullback.snd onePoint leg, ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← fiberIso_hom]
  simp

/-- A residue split closed fiber does not give even one nonempty open section. -/
lemma quadratic_no_nonempty_open_section :
    ¬ ∃ (U : line.Opens) (_ : Nonempty U) (s : U.toScheme ⟶ V), s ≫ leg = U.ι := by
  rintro ⟨U, hU, s, hs⟩
  exact no_open_section U hU s hs

/-- The positive construction uses generic-component geometry and actual residue maps. -/
example {X Y : Scheme} [IsAffine X] [IsAffine Y] (f : Y ⟶ X) [Etale f]
    (y : Y) (hy : closure {f y} ∈ irreducibleComponents X)
    [IsIso (f.residueFieldMap y)] :
    ∃ (U : X.Opens), f y ∈ U ∧ ∃ s : U.toScheme ⟶ Y, s ≫ f = U.ι :=
  Scheme.exists_open_section_of_affine_generic_point f y hy
end Examples.NisnevichLocalSplitting

namespace Examples.NisnevichLocalSplitting
open AlgebraicGeometry.Nisnevich AlgebraicGeometry.Nisnevich.Quadratic

/-- The quadratic cover's generic-point section retains a family label. The
non-open étale leg is ruled out by its proved absence of nonempty open sections. -/
lemma quadratic_generic_section_uses_open_member :
    ∃ (U : line.Opens), genericPoint line ∈ U ∧
      ∃ s : U.toScheme ⟶ punctured.toScheme, s ≫ punctured.ι = U.ι := by
  have hc := (family_iff members arrows).mp covering |>.1
  have hx : closure {genericPoint line} ∈ irreducibleComponents line := by
    rw [genericPoint_closure, irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  obtain ⟨U, hxU, i, s, hs⟩ := hc.exists_open_section_of_generic (genericPoint line) hx
  cases i
  · exact ⟨U, hxU, s, hs⟩
  · exact (no_open_section U ⟨⟨genericPoint line, hxU⟩⟩ s hs).elim
end Examples.NisnevichLocalSplitting
