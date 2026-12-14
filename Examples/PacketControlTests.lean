import Examples.PacketControlBits

namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket StackMachine
open OpenPacket (Index Env)
open Late (One Three free outer inner)
/-- Share x+1. When x is nonzero bind twice that shared result.
Otherwise bind twice x. Only the first arm contains a redundant test. -/
def sample (unused low : Bool) : Plan Source One :=
  .bind (.prim .succ (.var .here))
    (.branch (.var (.there .here))
      (.bind (.prim .twice (.var .here))
        (.branch (.prim .succ free) (.leaf (.request inner)) (.leaf (tagged unused outer))))
      (.bind (.prim .twice (.var (.there .here))) (.leaf (tagged low inner))))

def see (p : Plan Source One) (n : Nat) :=
  (p.dispatch []).execute denote nonzero (((),n),())

example : ((sample false false).dispatch []).listing =
    [.block 6, .block 6, .test, .block 6, .block 8, .test, .block 19, .mark true,
      .alternative, .block 20, .mark false, .join, .alternative, .block 7,
      .block 19, .mark false, .join] := rfl

example : ((sample false false).dispatch []).size = 96 ∧
    ((sample false false).prune.dispatch []).size = 66 := ⟨rfl,rfl⟩

example : see (sample false false) 0 = (((1,2),()),⟨[false],[false],40⟩) := rfl
example : see (sample false false) 3 = (((9,10),()),⟨[true,true],[true],48⟩) := rfl
example : see (sample false false).prune 3 = (((9,10),()),⟨[true],[true],39⟩) := rfl

example : (sample false false).emit.blocks [] ((),0) = 26 ∧
    (sample false false).emit.blocks [] ((),3) = 29 := ⟨rfl,rfl⟩

example : see (sample true true) 0 = (((1,2),()),⟨[false],[true],40⟩) := rfl
example : see (sample true true) 3 = see (sample false false) 3 := rfl

end SquareKit.FinalPacket.Origin.Plan

namespace SquareKit.FinalPacket.Origin.Plan
open FirstOrderCompiler LanguagePacket StackMachine
open Late (One)

/-- The unreachable mark is present in the stored code. It can be changed
without altering any part of an execution, including the instruction count. -/
theorem idle (n : Nat) {s} (z : Stack Nat s) :
    ((sample true false).dispatch s).marks ≠ ((sample false false).dispatch s).marks ∧
    ((sample true false).dispatch s).execute denote nonzero (((),n),z) =
      ((sample false false).dispatch s).execute denote nonzero (((),n),z) := by
  constructor
  · rw [marks_dispatch,marks_dispatch]
    exact (by decide : [true,true,false] ≠ [true,false,false])
  · rw [dispatch_correct,dispatch_correct]
    have eq : (sample true false).emit = (sample false false).emit := rfl
    rw [eq, overhead, overhead, eq]
    simp only [sample, retained, route, ran, active, eval, denote, decide_eq_true_eq,
      Nat.add_one_ne_zero, ne_eq, not_false_eq_true, ↓reduceIte]

theorem different_input :
    ((sample false false).dispatch []).execute modTwo id (((),false),()) |>.2.route =
      [false] := rfl

theorem control_loss :
    parity.Rel false (0 : Nat) ∧ parity.Rel false (2 : Nat) ∧
    (see (sample false false) 0).2.route ≠ (see (sample false false) 2).2.route ∧
    (see (sample false false) 0).2.marks ≠ (see (sample false false) 2).2.marks :=
  ⟨rfl,rfl,by decide,by decide⟩

end SquareKit.FinalPacket.Origin.Plan
