import Context

namespace Capability
open FirstOrderCompiler SquareKit.Author AuthorText

abbrev Plain := Target user_zero
abbrev plainOp := @supply _ Word user_zero appendWord user_blankOps

/-- Even the extended append target with empty cannot add a blue letter. -/
theorem monochrome (c : FirstOrderCompiler.Representation.Code Plain pairCtx) (x y : Word)
    (hx : blue ∉ x) (hy : blue ∉ y) :
    blue ∉ eval plainOp c ((),x,y) := by
  let r : Relational.RelRep := ⟨Word,Word,fun u _ => blue ∉ u⟩
  have law : FirstOrderRelations.Compatible r plainOp plainOp := by
    intro a b p u v hu
    cases p with
    | join =>
      change (blue ∉ u.1) ∧ (blue ∉ u.2) at hu
      change blue ∉ u.1 ++ u.2
      exact fun h => (List.mem_append.mp h).elim hu.1 hu.2
    | call i => exact List.not_mem_nil
  exact FirstOrderRelations.eval_related _ _ _ law c (x := ((),x,y)) (y := ((),x,y))
    ⟨trivial,hx,hy⟩

theorem insufficient (c : FirstOrderCompiler.Representation.Code Plain pairCtx) (s : Tail) (z : StackOf s) :
    StackMachine.run plainOp ((compile (StackMachine.target _ plainOp) c).code s)
      (((),[red],[]),z) ≠
      run (n := user_profile) user_taggedHandler user_taggedOps user_capture [red] [] s z := by
  rw [StackMachine.compile_correct, order]
  intro h
  have e := monochrome c [red] [] (by decide) (by decide)
  rw [(Prod.mk.inj h).1] at e
  exact e (by decide)

end Capability
