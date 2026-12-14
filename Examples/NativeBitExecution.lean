import Examples.NativeBitImage

namespace SquareKit.NativeBit.Semantics.Feeds
open FirstOrderCompiler FlagPacket StackMachine

variable (r : Plan) {tail : List Ty}

/-- What a client sees if it reads only the policy and always feeds the old slots. -/
def old (p : Policy) (x : Nat) (a : Bool) (z : Stack Nat tail) :=
  (branchCode tail p).execute interpret flagTest (pack (x, a), z)

theorem old_packet (z : Stack Nat tail) :
    packetOK r.policy r.steps r.switch = true ↔ ∀ x a b,
      (old r.policy x a z).1 =
      ((r.machine tail).execute interpret flagTest (runtime x a b, z)).1 := by
  rw [packets]
  unfold Agrees old
  simp only [(branching _ _ z).1, (r.executed _ _ _ z).1, Prod.mk.injEq, and_true]
  rfl

theorem old_route (z : Stack Nat tail) :
    routeOK r.policy r.steps r.switch = true ↔ ∀ x a b,
      (old r.policy x a z).2.route =
      ((r.machine tail).execute interpret flagTest (runtime x a b, z)).2.route := by
  rw [controls]
  unfold Agrees old
  simp only [(branching _ _ z).2.1, (r.executed _ _ _ z).2.1]
  rfl

theorem old_result (z : Stack Nat tail) :
    resultOK r.policy r.steps r.switch = true ↔ ∀ x a b,
      (old r.policy x a z).1.1.2 =
      ((r.machine tail).execute interpret flagTest (runtime x a b, z)).1.1.2 := by
  rw [results]
  unfold Agrees old
  simp only [(branching _ _ z).1, (r.executed _ _ _ z).1]
  rfl

end SquareKit.NativeBit.Semantics.Feeds
