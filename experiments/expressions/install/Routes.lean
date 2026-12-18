import Examples.LexicalWork

set_option autoImplicit false
set_option warningAsError true
namespace InstalledPull
open Examples.Lexical

def route (order : List String) (overlay : Option String) (key : String) : Table
  | .order => .order order
  | .entry .localName "entry" => .alias key
  | .entry (.provider "base") "clock" => .direct "Engines" "rich" 1
  | .entry (.provider "extra") "clock" =>
    match overlay with
    | some x => .direct "Engines" x 1
    | none => .absent
  | _ => .absent

def lookup (order : List String) (overlay : Option String) (key : String) : String :=
  detail ((resolve 8 [] "entry").run (route order overlay key))

end InstalledPull
