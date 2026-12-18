import Init

set_option autoImplicit false
set_option warningAsError true

namespace Bounded
variable {S I O : Type}

abbrev Step (S I O : Type) := S → I → O × S

def run (p : Step S I O) (s : S) : List I → List O × S
  | [] => ([],s)
  | i :: is =>
    let (o,t) := p s i
    let (os,u) := run p t is
    (o :: os,u)

inductive Reply where
  | quiet
  | output (value : Nat × Nat)
  | ended
  deriving Repr, DecidableEq

structure Position where
  left : Nat
  right : Nat
  held : Option Nat
  deriving Repr, DecidableEq

def start : Position := ⟨0,0,none⟩

def tick : Step Position Unit Reply
  | ⟨a,b,none⟩, _ => (.quiet,⟨a+1,b,if a % 2 == 0 then some a else none⟩)
  | ⟨a,b,some v⟩, _ =>
    if b % 3 == 0 then (.output (v,b),⟨a,b+1,none⟩)
    else (.quiet,⟨a,b+1,some v⟩)

inductive Command where
  | pull | close
  deriving Repr, DecidableEq

def serve {T : Type} (p : Step T Unit Reply) : Step (Option T) Command Reply
  | none, _ | _, .close => (.ended,none)
  | some s, .pull => Prod.map id some (p s ())

def budget (s : Position) (n : Nat) := run tick s (List.replicate n ())

end Bounded
