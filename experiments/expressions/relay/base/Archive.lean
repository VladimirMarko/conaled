import Parts

namespace Archive
open Shelf Segment

def record (s u v : Word) := beta s (mark s u) (mark s v)

theorem record_eq (s u v : Word) : record s u v = mark s (v ++ u) :=
  beta_mark s u v

end Archive
