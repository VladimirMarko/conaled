import Styled
import StyleControls

namespace Style
open AuthorText

def recover (e : user_Edit) : Edit := e Edit .skip .chooseStyle .stamp .seq .locally

theorem fold_eq {e : user_Edit} (h : user_Generated e) (A : Type) (write : Bool → A → A)
    (draw : A → A) (close : A → A → A) :
    user_act A write draw close e = act write draw close (recover e) := by
  refine h (fun p => user_act A write draw close p = act write draw close (recover p))
    rfl (fun _ => rfl) rfl ?_ ?_
  · intro p q u v
    have joined := congrArg₂ (fun f g : A → A => g ∘ f) u v
    exact joined
  · intro p u
    exact congrArg (fun f : A → A => fun d => close d (f d)) u

theorem direct {e : user_Edit} (h : user_Generated e) (d : Doc) {s}
    (z : StackMachine.Stack Doc s) :
    execute paint mark restore (recover e) d z = (user_run e d,z) := by
  rw [complete,← fold_eq h]
  rfl

theorem stored {e : user_Edit} (h : user_Generated e) (r : Stored) {s}
    (z : StackMachine.Stack Stored s) :
    execute change cons (reset 0) (recover e) r z = (user_store e r,z) := by
  rw [complete,← fold_eq h]
  rfl

theorem compiled {e : user_Edit} (h : user_Generated e) (r : Stored) {s t}
    (z : StackMachine.Stack Stored s) (w : StackMachine.Stack Doc t) :
    decode (execute change cons (reset 0) (recover e) r z).1 =
      (execute paint mark restore (recover e) (decode r) w).1 := by
  rw [stored h,direct h]
  exact user_comparison e h r

theorem characterized (x y : Doc) : user_Agree x y ↔ x = y :=
  ⟨user_necessary x y,user_enough x y⟩

example : recover user_trial = exampleEdit := rfl

example (d : Doc) : user_run user_trial d = ((d.1 ++ [true]) ++ [d.2],d.2) := rfl

#eval printedAt (recover user_trial) ([],false)
#eval shownAt (recover user_trial) ([],false,7)

end Style
