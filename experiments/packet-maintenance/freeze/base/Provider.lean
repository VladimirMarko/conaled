import Examples.PacketReplay
import Examples.LexicalWork

namespace Trial
open Examples.Lexical

def order := ["base"]
def overlay : Option Bool := none
def table : Table
  | .order => .order order
  | .entry .localName "entry" => .alias "pick"
  | .entry (.provider "base") "pick" => .direct "Provider" "first" 1
  | .entry (.provider "extra") "pick" =>
    match overlay with
    | none => .absent
    | some b => .direct "Provider" (if b then "first" else "second") 1
  | _ => .absent

def lookup := (resolve 8 [] "entry").run table

def preference : Option Bool :=
  match lookup.1 with
  | .found _ "Provider" "first" 1 => some true
  | .found _ "Provider" "second" 1 => some false
  | _ => none

abbrev Raw := Nat × Bool
structure Saved where
  fields : Raw
  deriving Repr, DecidableEq

def save (r : Raw) : Saved := ⟨r⟩
def restore (s : Saved) := s.fields
theorem roundTrip (r : Raw) : restore (save r) = r := rfl

class Choice where
  prefer : Bool

@[instance_reducible] def first : Choice := ⟨true⟩
@[instance_reducible] def second : Choice := ⟨false⟩

end Trial
