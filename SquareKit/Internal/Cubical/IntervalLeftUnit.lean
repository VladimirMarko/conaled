import SquareKit.Internal.Cubical.Interval

/-! The left unit for the De Morgan connection. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical

theorem Cube.one_meet {I : Cube} (r : Cube.Hom I ⟨1⟩) :
    Cube.meet (Cube.endpoint I true) r = r := by
  refine Quotient.inductionOn r ?_
  intro r
  exact Quotient.sound (fun i => (Expr.Conv.meet_comm _ _).trans (.meet_one (r i)))

end SquareKit.Cubical
