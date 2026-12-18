import Lookup

/-! Each process evaluates just one route for one request list. -/
set_option autoImplicit false
set_option warningAsError true
open FiniteProbe

@[noinline, nospecialize] def generic (f : Row) (xs : List Index) := xs.map f

@[noinline, specialize] def specialized (f : Row) (xs : List Index) := xs.map f

@[noinline] def localProjection (seed : Nat) : Row :=
  (Vector.ofFn (produce seed)).get

theorem mapped (seed : Nat) (xs : List Index) :
    generic (projected seed) xs = xs.map (stored seed).get ∧
    specialized (projected seed) xs = xs.map (stored seed).get := by
  have e : projected seed = (stored seed).get := funext fun i =>
    (same seed i).2.1.trans (same seed i).1.symm
  rw [e]
  exact ⟨rfl,rfl⟩

def run (name : String) (seed : Nat) (xs : List Index) : Option (List Nat) :=
  match name with
  | "direct" => some (xs.map (produce seed))
  | "vector" => some (xs.map (stored seed).get)
  | "function" => some (xs.map (projected seed))
  | "local" => some (xs.map (localProjection seed))
  | "let" => some (xs.map (promised seed))
  | "eta" => some (xs.map (expanded seed))
  | "inline" => some (xs.map (inlineProjected seed))
  | "pair" => some (xs.map (captured seed).1)
  | "deferred" => some (xs.map (deferred seed).1)
  | "generic" => some (generic (projected seed) xs)
  | "specialized" => some (specialized (projected seed) xs)
  | "bound" =>
    let t := Vector.ofFn (produce seed)
    some (xs.map t.get)
  | _ => none

def main (args : List String) : IO Unit := do
  let name :: s :: rest := args | throw (IO.userError "expected route and seed")
  let some seed := s.toNat? | throw (IO.userError "bad seed")
  let xs ← rest.mapM fun arg => do
    let some i := arg.toNat? | throw (IO.userError "bad index")
    if h : i < 8 then pure (⟨i,h⟩ : Index) else throw (IO.userError "out of bounds")
  let some ys := run name seed xs | throw (IO.userError "unknown route")
  IO.println ys
