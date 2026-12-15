import Request
import Peel
import Alternative
import Installed

namespace TwoPeels
open Starter

theorem agreement (x y : Word) :
    let requested := meaning selected (fun i => if i then y else x)
    Peel.entry.execute (x,y) = requested ∧
    Alternative.entry.execute (x,y) = requested ∧
    Projects.P_Peel.entry_go.execute (x,y) = requested := by
  dsimp only
  rw [selected_result, (Peel.installed x y).2.2, Alternative.installed, Installed.installed]
  rcases x with _|⟨_,_|⟨_,_⟩⟩ <;>
    simp [Peel.answer, Alternative.answer, Installed.wanted, expected, List.append_assoc]

#print axioms agreement
end TwoPeels
