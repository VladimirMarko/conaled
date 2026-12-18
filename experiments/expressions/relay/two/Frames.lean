import Parts

set_option autoImplicit false
set_option warningAsError true
namespace Shelf
open Segment

theorem frame_of_eq (s x : Word) (u : Part s) (k : Part s → Part s) (y : Word)
    (saved : u = mark s x) (h : k (mark s x) = mark s y) :
    frame s u k = mark s (x ++ y) :=
  saved.symm ▸ frame_mark s x k y h

end Shelf
