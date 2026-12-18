import Parts
open Shelf Segment
namespace Direct
abbrev lower := Shelf.alpha
abbrev upper := Shelf.beta
def link (s : Word) (f g : Part s → Part s) (a b : Part s) : Part s :=
  frame s (lower s b a) (fun r => upper s (g (f r)) r)
end Direct
