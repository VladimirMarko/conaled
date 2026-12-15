import Binary

namespace ScopedSharing.Fast

open FirstOrderCompiler SquareKit.Author StackMachine Resources.FoldCompiler

/-- Charge one square per remaining bit and an extra join for each set bit. -/
def bill (square extra : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => bill square extra (m / 2) + square + if m % 2 = 0 then 0 else extra
termination_by k => k

theorem power_calls (m : Nat) :
    bodyCost (fun _ => 1) (powers m) = bill 1 1 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [bill,powers]; rfl
    | succ k =>
      rw [bill, powers, ← ih (k / 2) (by omega)]
      split <;> rfl

variable {A : Type} (f : A → A → A)

theorem power_steps (m : Nat) (s : Tail) :
    steps f (powers m) s = 1 + bill 17 9 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => rw [bill,powers]; rfl
    | succ k =>
      rw [bill, powers]
      have h := ih (k / 2) (by omega)
      split
      · rw [twice_steps, h]; omega
      · unfold joinCode
        rw [cat_steps, twice_steps, h]
        have one : steps f (.var .here : Code 1) s = 1 := rfl
        rw [one]; omega

theorem fast_calls (m : Nat) (s : Tail) :
    Traversal.calls ((compile (target _ (binaryMeaning A f)) (emitFast (m+1))).code s) =
      2 + (m+1) * (3 + bill 1 1 m) := by
  unfold emitFast
  rw [loop_calls]
  change 2 + (m+1) * (2 + bodyCost (fun _ => 1) (powers m) + 1) = _
  rw [power_calls, Nat.add_right_comm]

theorem fast_steps (m : Nat) (s : Tail) :
    steps f (emitFast (m+1)) s = 29 + (m+1) * (45 + bill 17 9 m) := by
  have hx : steps f outerSeed s = 12 :=
    (cat_steps (n := 0) f (firstArg binarySig) (secondArg binarySig) s).trans rfl
  have hy : steps f innerSeed s = 12 := by unfold innerSeed; rw [cat_steps]; rfl
  unfold emitFast
  rw [loop_steps, hx, body, joinCode, cat_steps, twice_steps, hy, power_steps]
  exact congrArg (fun v => 29 + (m+1) * v) (show 7 + (12+17+(1+bill 17 9 m)+8) = 45 + bill 17 9 m by omega)

end ScopedSharing.Fast
