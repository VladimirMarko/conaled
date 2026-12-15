import TurnClass
import Applications.Stack.PrimitiveCalls

namespace Capability
open FirstOrderCompiler.Representation
open SquareKit.Author AuthorText FirstOrderCompiler StackMachine.Traversal

def reverseOps : Ops user_profile Word :=
  splitBit (fun i => (Fin (user_profile i) → Word) → Word)
    (fun _ => []) (fun v => (v (0 : Fin 1)).reverse)

theorem lawful_reverse : user_inverseTag Word appendWord reverseOps :=
  fun x => List.reverse_reverse x

private theorem taggedOps_not_inverse : ¬ user_inverseTag Word appendWord user_taggedOps := by
  intro p
  have h : [blue, blue] = [] := p []
  cases h

def turnCode := emit (asHandler (selected user_recoveredTurn))

theorem capture (x y : Word) (s : Tail) (z : StackOf s) :
    StackMachine.run (supply appendWord reverseOps)
      ((compile (StackMachine.target _ (supply appendWord reverseOps))
        (turnCode user_capture)).code s) (((), x, y), z) =
      ((y ++ y.reverse) ++ (x ++ x.reverse), z) := by
  refine (execute_turn user_askTurn user_lawTurn _ _ lawful_reverse x y user_capture s z).trans ?_
  change ((y.reverse.reverse ++ y.reverse) ++ (x.reverse.reverse ++ x.reverse), z) = _
  rw [List.reverse_reverse, List.reverse_reverse]

def twice :=
  user_local Letter (user_cat Letter user_xref user_yref)
    (user_cat (user_More Letter) (user_here Letter) (user_here Letter))

def unused := user_local Letter (user_cat Letter user_xref user_yref) (user_outer Letter user_xref)

def callsOn (t : user_Term) (s : Tail) :=
  StackMachine.Traversal.calls ((compile (StackMachine.target _ (supply appendWord reverseOps)) (turnCode t)).code s)

private theorem callsOn_capture (s : Tail) : callsOn user_capture s = 5 := by
  unfold callsOn
  rw [calls_compile]
  rfl

private theorem callsOn_twice (s : Tail) : callsOn twice s = 9 := by
  unfold callsOn
  rw [calls_compile]
  rfl

private theorem callsOn_unused (s : Tail) : callsOn unused s = 0 := by
  unfold callsOn
  rw [calls_compile]
  rfl

/-- The short implementation and the longer spelling separate outside the theory. -/
private theorem long_ne_selected_on_taggedOps :
    asHandler Involution.long Word appendWord user_taggedOps [] id ≠
    asHandler (selected user_recoveredTurn) Word appendWord user_taggedOps [] id := by
  change [blue, blue, blue] ≠ [blue]
  decide

end Capability
