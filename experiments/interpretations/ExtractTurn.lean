import Forced
import Examples.ForcedSource

namespace TurnTrial
open SquareKit.FiniteTheory.Translation SquareKit.FiniteTheory.Translation.Completion

def resultText (cache : Bool) :=
  (recover (dest basic) (dest changed) sameInputs cache (3,1)).map
    fun t => display (sourceOf t.val)

#eval resultText false
#eval resultText true
#eval (slots sameInputs).values.map (·.val)

example : resultText false = some "@turn((#0,#1))" := by decide +kernel

end TurnTrial
