import Readback

namespace Installation.Ordered
open Applications.Selection.CoordinateQueries

variable {n : Nat}

/-- Exact contents of a provider in the restricted format.
Imports must be strictly earlier in the fixed rank. -/
structure Module (n : Nat) where
  imports : List (Fin n)
  writes : List String
  deriving DecidableEq, Repr

abbrev Cell (n : Nat) := Option (Module n)
abbrev Output (n : Nat) := List (Fin n × List String)

inductive Task (n : Nat) where
  | visit (i : Fin n)
  | finish (i : Fin n) (updates : List String)

inductive Request (n : Nat) where
  | done (out : Option (Output n))
  | read (i : Fin n) (fallback : Bool) (tail : List (Task n)) (acc : Output n)

def resume : List (Task n) → Output n → Request n
  | [], acc => .done (some acc.reverse)
  | .finish i ws :: t, acc => resume t ((i,ws)::acc)
  | .visit i :: t, acc =>
    if i ∈ acc.map Prod.fst then resume t acc else .read i false t acc

def advance (r : Request n) (a : Cell n) : Request n :=
  match r, a with
  | .done out, _ => .done out
  | .read i false t acc, none => .read i true t acc
  | .read _ true _ _, none => .done none
  | .read i _ t acc, some m =>
    if m.imports.all (fun j => j < i) then
      resume (m.imports.map Task.visit ++ .finish i m.writes :: t) acc
    else .done none

def next (root : Fin n) : Protocol (n+n) (Cell n) (Option (Output n)) :=
  fun h =>
    match h.reverse.foldl (fun r p => advance r p.2) (.read root false [] []) with
    | .done v => .inl v
    | .read i fallback _ _ => .inr (if fallback then i.natAdd n else i.castAdd n)

abbrev Evidence (n : Nat) := Fin (n+n) → Option (Cell n)

def load (root : Fin n) (cells : Evidence n) (budget : Nat) :=
  drive (next root) cells [] budget

theorem reuse (root : Fin n) {old new : Evidence n} {k k' : Nat}
    {t : Transcript (n+n) (Cell n)} {out : Output n}
    (built : load root old k = some (t,some out))
    (same : agrees new t = true) (fuel : t.length < k') :
    load root new k' = some (t,some out) := by
  have run := covered (x := fun i => (old i).getD none) built (by
    intro i a h
    simp [h])
  exact hit run same fuel

end Installation.Ordered
