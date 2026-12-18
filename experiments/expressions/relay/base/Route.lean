import Parts
open Shelf Segment
namespace Direct
abbrev lower := Shelf.alpha
abbrev upper := Shelf.beta
def link (s : Word) (f g : Part s → Part s) (a b : Part s) : Part s :=
  frame s a (fun r => lower s (f r) (g b))
end Direct
