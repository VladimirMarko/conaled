import Parts

namespace Journal
open Shelf Segment

def book (s u v : Word) := frame s (mark s u) (fun _ => mark s v)

theorem book_eq (s u v : Word) : book s u v = mark s (u ++ v) :=
  frame_mark s u _ v rfl

end Journal
