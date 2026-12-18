import Applications.Memoization.TupleCases

/-! # Live tuple lookup controls for the interpreter and native backend -/
set_option autoImplicit false
set_option warningAsError true
open Applications.Memoization.TupleCases
namespace TupleProbe

structure Reader (n : Nat) where
  read : Fin n → Nat

def mark {α : Type} (trace : Bool) (label : String) (n : Nat) (k : Unit → α) : α :=
  if trace then dbgTrace s!"{label} {n}" k else k ()

/-- Package the whole chain before the loop, including the unused suffix. -/
def build (trace : Bool) (m : Mode) : (xs : List Nat) → Reader xs.length
  | [] => ⟨Fin.elim0⟩
  | a :: xs =>
    let tail := build trace m xs
    mark trace "build" xs.length fun _ =>
      ⟨fun i => mark trace "visit" i.val fun _ => select m a tail.read i⟩

theorem build_eq (m : Mode) (xs : List Nat) :
    (build false m xs).read = chain m xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change select m a (build false m xs).read = select m a (chain m xs)
    rw [ih]

def reader (trace : Bool) (name : String) (seed : Nat) : Option (Reader 17) :=
  let xs := List.ofFn (fun i : Fin 17 => seed + i.val)
  let v := Vector.ofFn (fun i : Fin 17 => seed + i.val)
  have h : xs.length = 17 := List.length_ofFn
  let prebuilt := fun m => cast (congrArg Reader h) (build trace m xs)
  let load := fun i : Fin 17 => mark trace "load" i.val fun _ => v.get i
  match name with
  | "array" => some ⟨load⟩
  | "split" => some ⟨select .induction seed (fun i => load i.succ)⟩
  | "chain" => some ⟨fun i => chain .induction xs (i.cast h.symm)⟩
  | "cases" => some (prebuilt .induction)
  | "match" => some (prebuilt .direct)
  | "pred" => some (prebuilt .predecessor)
  | _ => none

@[noinline] def repeatRead (r : Reader 17) (i : Fin 17) (n : Nat) : Nat := Id.run do
  let mut acc := 0
  for _ in [:n] do
    acc := acc + r.read i
  return acc

end TupleProbe

def main (args : List String) : IO Unit := do
  let [flag, name, s, j, count] := args | throw (IO.userError "expected flag mode seed index count")
  let some seed := s.toNat? | throw (IO.userError "seed")
  let some i := j.toNat? | throw (IO.userError "index")
  let some n := count.toNat? | throw (IO.userError "count")
  if h : i < 17 then
    let some r := TupleProbe.reader (flag == "trace") name seed | throw (IO.userError "mode")
    let t ← IO.monoNanosNow
    let result := TupleProbe.repeatRead r ⟨i,h⟩ n
    IO.println s!"{result} {(← IO.monoNanosNow) - t}"
  else throw (IO.userError "range")
