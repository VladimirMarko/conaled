import Unary
import Context

namespace Capability.Partial
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation

abbrev action := @supply _ Word profile appendWord unaryOps

theorem nonempty (c : Code (Target profile) pairCtx) (x y : Word)
    (hx : x ≠ []) (hy : y ≠ []) : eval action c ((),x,y) ≠ [] := by
  let r : Relational.RelRep := ⟨Word,Word,fun u _ => u ≠ []⟩
  have compatible : FirstOrderRelations.Compatible r action action := by
    intro a b p u v h
    cases p with
    | join =>
      change u.1 ≠ [] ∧ u.2 ≠ [] at h
      exact fun e => h.1 (List.append_eq_nil_iff.mp e).1
    | call i =>
      change snoc _ blue ≠ []
      simp [snoc]
  exact FirstOrderRelations.eval_related _ _ _ compatible c (x := ((),x,y)) (y := ((),x,y))
    ⟨trivial,hx,hy⟩

theorem missing (c : Code (Target profile) pairCtx) (s : Tail) (z : StackOf s) :
    StackMachine.run action ((compile (StackMachine.target _ action) c).code s)
      (((),[red],[red]),z) ≠ run (n := user_profile) (asHandler needs) user_taggedOps
        need [red] [red] s z := by
  unfold run
  rw [StackMachine.compile_correct]
  intro h
  have eq := h.trans (correct (n := user_profile) _ (lawful needs) appendWord user_taggedOps [red] [red] need s z)
  exact nonempty c [red] [red] (by decide) (by decide) (Prod.mk.inj eq).1

#print axioms missing

end Capability.Partial
