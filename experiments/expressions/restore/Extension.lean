import Derive

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation
variable {A : Type}

theorem through_unit (h : BothUnits) (law : Preserved h) : Law (n := user_profile) (user_derive h) := by
  intro X Y f g d e s t b c k hs hb hf hd
  have restore (x : Option X) :
      k (user_restore X d x) = user_restore Y e (x.map k) := by
    cases x
    · exact hd red _ _ (fun i => Fin.elim0 i)
    · rfl
  refine user_through user_keepLeft user_keepRight h law (PlusOne X) (PlusOne Y)
    (user_unital X f) (user_unital Y g) (user_liftedOps X d) (user_liftedOps Y e)
    (user_leftLift X f d) (user_rightLift X f d) (user_leftLift Y g e) (user_rightLift Y g e)
    (older X s) (older Y t) (fun x => older X (b (user_restore X d x)))
    (fun y => older Y (c (user_restore Y e y))) (Option.map k) (congrArg some hs) ?_ ?_ ?_
    X Y k (user_restore X d) (user_restore Y e) ?_
  · intro x
    exact congrArg some ((hb _).trans (congrArg c (restore x)))
  · intro x y
    cases x with
    | none => rfl
    | some v =>
      cases y with
      | none => rfl
      | some w => exact congrArg some (hf v w)
  · intro i x y r
    cases i
    · rfl
    · refine congrArg some (hd blue _ _ ?_)
      intro j
      exact (restore (x j)).trans (congrArg (user_restore Y e) (r j))
  · exact restore

theorem canonical (f : A → A → A) (d : Ops user_profile A) : user_extensional A f d := by
  intro i v
  cases i
  · exact congrArg (d red) (funext (fun j => Fin.elim0 j))
  · exact congrArg (d blue) (funext (fun j => congrArg v (Subsingleton.elim (α := Fin 1) _ j)))

theorem short_recipe : selected user_recoveredTurn = selected user_shortTurn := rfl

theorem execute_turn (h : user_TurnRequest)
    (law : user_RespectsRules user_inverseTag user_extensional h)
    (f : A → A → A) (d : Ops user_profile A) (p : user_inverseTag A f d)
    (x y : A) (t : user_Term) (s : Tail) (z : StackMachine.Stack A s) :
    StackMachine.run (supply f d)
      ((compile (StackMachine.target _ (supply f d))
        (emit (asHandler (selected (user_repaired h law))) t)).code s)
      (((), x, y), z) =
      (localFold (h A f d p (canonical f d)) f x y t, z) :=
  compiled _ f d _ (agrees_at _ _ h _ (user_repairFit h law) A f d p (canonical f d)) x y t s z

end Capability
