import Examples.UnaryFailure
import Examples.UnaryReadings

namespace UnaryBody
open SquareKit.FiniteGeneration VariantCheck

def numbers (n : Nat) : Enumeration (Fin n) :=
  ⟨List.finRange n, List.mem_finRange⟩

def maps (n : Nat) : Enumeration (Fin n → Fin n) :=
  ⟨(numbers n).tuples n, (numbers n).mem_tuples n⟩

def letters : Enumeration (Option Unit) := ⟨[none,some ()], by intro x; cases x <;> simp⟩

def exhibit (u : Fin 4 → Fin 4) (h : transfer u = false) :=
  counter (fun x y => report x = y) (one u inspectBoth) (one id sample) letters
    (numbers 4) (numbers 2) (product (maps 4) (maps 2)) h

def observeFailure {I : Type} (a : Model I (Fin 4)) (b : Model I (Fin 2))
    (f : Failure (fun x y => report x = y) a b) :=
  ((compile f.term).outer, (compile f.term).base.elim (fun _ => none) some,
    report (a.eval f.left f.term), b.eval f.right f.term)

def display (u : Fin 4 → Fin 4) :=
  if h : transfer u = false then
    some (observeFailure _ _ (exhibit u h))
  else none

#eval display alter
end UnaryBody
