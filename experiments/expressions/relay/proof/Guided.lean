import Parts
import General
import Frames

set_option autoImplicit false
set_option warningAsError true

namespace Cancellation
open Shelf Segment

theorem recover (x u v : Word)
    (p : Part (x ++ (x ++ v))) (saved : p = mark (x ++ (x ++ v)) x) :
    let s := x ++ (x ++ v)
    (frame s p (fun r => alpha s (mark s u) r)).observe = read s s ↔ u = v := by
  intro s
  have child : alpha s (mark s u) (mark s x) = mark s (x ++ u) := by
    exact alpha_mark s u x
  have packet : frame s p (fun r => alpha s (mark s u) r) = mark s (x ++ (x ++ u)) := by
    exact frame_of_eq s x p (fun r => alpha s (mark s u) r) (x ++ u) saved child
  rw [packet]
  refine (test_exact (x ++ (x ++ u)) s).trans ?_
  change x ++ (x ++ u) = x ++ (x ++ v) ↔ u = v
  constructor
  · intro h
    exact List.append_cancel_left (List.append_cancel_left h)
  · intro h
    rw [h]

end Cancellation
