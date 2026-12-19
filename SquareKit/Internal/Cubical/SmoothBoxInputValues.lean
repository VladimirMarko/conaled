import SquareKit.Internal.Cubical.SmoothBoxInput
import SquareKit.Internal.Cubical.SmoothPathArguments

/-! Interpret the two boxes on the generic triple, and the diagonal
loop by reflexivity in the singleton path display. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u v
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {I J K L M T : Type v}

abbrev first (N : PathCode F) := introMap N.q N.x
abbrev projection (N : PathCode F) := delta (PathTerm.first N)
abbrev Point (N : PathCode F) :=
  δ ((paths N.t N.ends).obj here) ⟶ Flat.space N.q
abbrev second (N : PathCode F) : Point N := delta (PathTerm.index N) ≫ Flat.box N.q
abbrev Datum (N : PathCode F) :=
  δ (F.total.obj here) ⟶ N.marked.boxPaths.total

structure Typed (N : PathCode F) (z : Point N) : Prop where
  over : z ≫ Flat.display N.q = projection N
  diagonal : delta N.marked.reflIndex ≫ z = first N

theorem left_typed (N : PathCode F) : Typed N (projection N ≫ first N) := by
  constructor
  · exact (Category.assoc _ _ _).trans ((congrArg (projection N ≫ ·)
      (intro_over N.q N.marked.point)).trans (Category.comp_id _))
  · exact (congrArg (fun t => delta t ≫ first N) (PathTerm.first_refl N)).trans (Category.id_comp _)

theorem right_typed (N : PathCode F) : Typed N (second N) := by
  constructor
  · erw [second, Category.assoc, Flat.box, Flat.display, leaf_over]
    rfl
  · have l : N.marked.reflIndex ≫ PathTerm.index N = N.x.app here :=
      NatTrans.congr_app N.marked.refl_over here
    exact congrArg (fun t => delta t ≫ Flat.box N.q) l

abbrev refl (N : PathCode F) : Datum N := (refl_point (intro_over N.q N.marked.point)).choose
theorem refl_over (N : PathCode F) : refl N ≫ N.marked.boxPaths.display = first N :=
  (refl_point (intro_over N.q N.marked.point)).choose_spec.1
theorem refl_line (N : PathCode F) : N.marked.boxPaths.line (refl N) = Line.const (first N) :=
  (refl_point (intro_over N.q N.marked.point)).choose_spec.2

structure Valuation (N : PathCode F) (I J : Type v) where
  points : I → Point N
  loops : J → Datum N
  typed : ∀ i, Typed N (points i)
  over : ∀ j, loops j ≫ N.marked.boxPaths.display = first N

variable (r : Valuation N I J)

def endpoint : Endpoint I → Point N
  | .var i => r.points i
  | .first => projection N ≫ first N
  | .second => second N

def datum : Loop J → Datum N
  | .var j => r.loops j
  | .refl => refl N

theorem typed (t : Endpoint I) : Typed N (endpoint r t) := by
  cases t with
  | var i => exact r.typed i
  | first => exact left_typed N
  | second => exact right_typed N

theorem over (t : Loop J) : datum r t ≫ N.marked.boxPaths.display = first N := by
  cases t with
  | var j => exact r.over j
  | refl => exact refl_over N

theorem loop_end (t : Loop J) (b : Bool) :
    (N.marked.boxPaths.line (datum r t)).atEnd b = first N := by
  rw [Along.line_end, over]
  cases b
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ first N) (intro_over N.q N.marked.point)).trans (Category.id_comp _))
  · exact Category.comp_id _

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
