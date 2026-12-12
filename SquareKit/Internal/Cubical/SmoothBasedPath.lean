import SquareKit.Internal.Cubical.SmoothVerticalAlong
import SquareKit.Internal.Cubical.SmoothFiberContraction

/-! Paths ending at a section, with the initial point left free. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Box PathStart
universe u
variable {X W : Ordinary.{u}} {p : X ⟶ W} {y : W ⟶ X} (hy : y ≫ p = 𝟙 W)

namespace Based
def ends (p : X ⟶ W) (y : W ⟶ X) : Bool → (X ⟶ X) := Bool.rec (𝟙 X) (p ≫ y)
theorem family (hy : y ≫ p = 𝟙 W) : Vertical.Along p p (ends p y) where
  over i := by
    cases i
    · exact Category.id_comp _
    · change (p ≫ y) ≫ p = p
      rw [Category.assoc, hy, Category.comp_id]

abbrev paths (hy : y ≫ p = 𝟙 W) := (family hy).total
abbrev display (hy : y ≫ p = 𝟙 W) := (family hy).display
abbrev path (hy : y ≫ p = 𝟙 W) := (family hy).line (𝟙 _)
abbrev base (hy : y ≫ p = 𝟙 W) := display hy ≫ p

theorem start : (path hy).atEnd false = display hy :=
  ((family hy).line_end _ false).trans ((Category.comp_id _).trans (Category.id_comp _))

theorem finish : (path hy).atEnd true = base hy ≫ y :=
  ((family hy).line_end _ true).trans ((congrArg (· ≫ p ≫ y) (Category.id_comp _)).trans
    (Category.assoc _ _ _).symm)

theorem above : (path hy).Above p (Line.const (base hy)) := (family hy).line_above _

theorem center_exists : ∃ c : W ⟶ paths hy, c ≫ display hy = y ∧ (family hy).line c = Line.const y := by
  apply (family hy).line_exists y (Line.const y) (fun _ _ => rfl)
  intro i
  cases i
  · exact (Category.comp_id _).symm
  · change y = y ≫ p ≫ y
    rw [← Category.assoc, hy, Category.id_comp]

def center := (center_exists hy).choose
theorem center_over : center hy ≫ display hy = y := (center_exists hy).choose_spec.1
theorem center_line : (family hy).line (center hy) = Line.const y := (center_exists hy).choose_spec.2

abbrev suffix := ((path hy).reindex (parameter (Extent.top (paths hy)))).tail (axis _)

theorem contraction : ∃ K : Line (paths hy) (paths hy), K.Above (display hy) (path hy) ∧
    K.atEnd false = 𝟙 _ ∧ K.atEnd true = base hy ≫ center hy := by
  obtain ⟨k, l, h⟩ := (family hy).line_exists (path hy).traceMap (suffix hy) (by
    intro X I z s
    exact (above hy z.x _).trans (above hy z.x z.r).symm) (by
    intro i
    cases i
    · exact (Line.tail_start _ _).trans (Category.comp_id _).symm
    · have b : (path hy).traceMap ≫ p = parameter (Extent.top _) ≫ base hy :=
        congrArg Line.traceMap (show (path hy).post p = Line.const (base hy) from Line.ext (above hy))
      change _ = (path hy).traceMap ≫ p ≫ y
      rw [← Category.assoc, b, Category.assoc]
      exact (Line.tail_finish _ _).trans (congrArg (parameter (Extent.top _) ≫ ·) (finish hy)))
  let K := Line.fromTrace k
  have u : K.Above (display hy) (path hy) := by
    intro Z I x s
    exact congrArg (fun m : cylinder (paths hy) ⟶ X => atLabel m (X := Z) (I := I) ⟨x, rfl, s⟩) l
  refine ⟨K, u, ?_, ?_⟩
  · apply (family hy).line_ext
    · exact (Line.Above.atEnd u false).trans ((start hy).trans (Category.id_comp _).symm)
    · change (family hy).line (Vertical.insert _ false ≫ k) = _
      rw [Vertical.Along.line_pre, h]
      apply Line.ext
      intro X I x r
      exact congrArg ((path hy).val x) (SectionSpace.zero_join r)
  · apply (family hy).line_ext
    · rw [Line.Above.atEnd u, finish, Category.assoc (base hy), center_over]
    · change (family hy).line (Vertical.insert _ true ≫ k) = _
      rw [Vertical.Along.line_pre, h, Vertical.Along.line_pre, center_line]
      apply Line.ext
      intro X I x r
      exact (congrArg ((path hy).val x) (Cube.one_join r)).trans
        (congrArg (fun m => atLabel m x) (finish hy))

end Based
end SquareKit.Cubical.SmoothModes
