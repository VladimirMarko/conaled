import Offer

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Pull.Driver
open FirstOrderCompiler

abbrev Pair := Nat × Nat
inductive PC where
  | boot | head | body | write | back
  deriving Repr, DecidableEq

inductive Instr where
  | init (next : PC)
  | check (live : PC)
  | invoke (next : PC)
  | publish (next : PC)
  | jump (next : PC)
  deriving Repr, DecidableEq

/-- Two stack subroutines and a closed table of branch targets. -/
structure Object (s t : Ty) where
  calls : Image s t
  fetch : PC → Instr

variable {s t : Ty}

def lower (image : Image s t) : Object s t where
  calls := image
  fetch
    | .boot => .init .head
    | .head => .check .body
    | .body => .invoke .write
    | .write => .publish .back
    | .back => .jump .head

abbrev Batch (S : Type) := List Pair × Option S

structure File (S : Type) where
  budget : Nat
  cursor : Option S
  staged : Option Pair
  rev : List Pair

variable {S : Type}

def File.call (r : File S) (step : Progress.Sequence.Step S Pair) : File S :=
  match r.cursor with
  | none => r
  | some s =>
    match step s with
    | .inl none => { r with cursor := none, staged := none }
    | .inl (some (v,t)) => { r with cursor := some t, staged := some v }
    | .inr t => { r with cursor := some t, staged := none }

def File.flush (r : File S) : File S :=
  match r.staged with
  | none => r
  | some v => { r with rev := v :: r.rev, staged := none }

/-- Outer none is interpreter fuel failure. A successful batch can contain a
halted cursor. The budget counts calls, independently of interpreter fuel. -/
def exec (o : Object s t) : Nat → PC → File (V (layout s t)) → Option (Batch (V (layout s t)))
  | 0, _, _ => none
  | fuel+1, pc, r =>
    match o.fetch pc with
    | .init next => exec o fuel next { r with cursor := some o.calls.beginAt }
    | .check live =>
      if r.budget == 0 || r.cursor.isNone then some (r.rev.reverse,r.cursor)
      else exec o fuel live { r with budget := r.budget - 1 }
    | .invoke next => exec o fuel next (r.call o.calls.step)
    | .publish next => exec o fuel next r.flush
    | .jump next => exec o fuel next r

def gas (n : Nat) := n * 4 + 1

def start (o : Object s t) (n : Nat) :=
  exec o (gas n + 1) .boot ⟨n,none,none,[]⟩

def more (o : Object s t) (cursor : Option (V (layout s t))) (n : Nat) :=
  exec o (gas n) .head ⟨n,cursor,none,[]⟩

def extend (o : Object s t) (prior : Option (Batch (V (layout s t)))) (n : Nat) := do
  let (xs,c) ← prior
  let (ys,d) ← more o c n
  return (xs ++ ys,d)

def session (o : Object s t) (ns : List Nat) :=
  ns.foldl (extend o) (start o 0)

end StreamBlocks.Pull.Driver
