import Client
import Forward
import Expansion

/-! The two modules keep distinct names for the two checked plans.
This client runs in the project with reversed emission. -/
namespace Emission
open ScopedFamily SquareKit.Author

example : selected.program = forward.program := rfl
example : selected.action ≠ forward.action := by decide

def observe (p : Plan) (y : Bool) := p.value List.append [false] [y]

theorem hidden : observe selected false = observe forward false := rfl

example : (observe forward true).take 4 = [true,false,true,false] := rfl
example : (observe selected true).take 4 = [true,true,false,false] := rfl

theorem visible : observe selected true ≠ observe forward true := by
  intro h
  have e := congrArg (List.take 4) h
  change [true,true,false,false] = [true,false,true,false] at e
  contradiction

theorem invalid : ¬ Agree selected forward := by
  rw [comparison]
  decide

theorem reversed (s : Tail) (z : StackOf s) :
    AuthorText.user_run AuthorText.user_example s [false] [true] z ≠
      (observe forward true, z) := by
  rw [Installed.execution Installed.installed]
  exact fun h => visible (congrArg Prod.fst h)

end Emission
