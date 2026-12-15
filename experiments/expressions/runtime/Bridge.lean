import WordVM
import Examples.ScopeLibrary

namespace WordVM
open SquareKit.Author StackMachine FirstOrderCompiler

abbrev Operation := SquareKit.FiniteTheory.Op binarySig

def value : (a : Ty) → Val Bits a → Data
  | .base, x => .bits x
  | .unit, _ => .unit
  | .prod a b, (x,y) => .pair (value a x) (value b y)

def stack : (s : List Ty) → Stack Bits s → List Data
  | [], _ => []
  | a :: s, (x,y) => value a x :: stack s y

def state (p : Val Bits a × Stack Bits s) : State := (value a p.1, stack s p.2)

def erase : Instr Operation a s b t → Instruction
  | .primitive _ => .append
  | .terminal => .unit
  | .dup => .dup
  | .fst => .fst
  | .snd => .snd
  | .swap => .swap
  | .push => .push
  | .pop => .pop

def emit : Program Operation a s b t → List Instruction
  | .nil => []
  | .cons i p => erase i :: emit p

theorem step_erase (i : Instr Operation a s b t) (p : Val Bits a × Stack Bits s) :
    step (erase i) (state p) =
      some (state (runInstr (binaryMeaning Bits appendWord) i p)) := by
  cases i with
  | primitive op =>
    cases op with
    | call sig h =>
      have e : sig = named 0 twoInputs := List.mem_singleton.mp h
      subst sig
      rfl
  | _ => rfl

theorem run_emit (prog : Program Operation a s b t) (p : Val Bits a × Stack Bits s) :
    run (emit prog) (state p) =
      some (state (StackMachine.run (binaryMeaning Bits appendWord) prog p)) := by
  induction prog with
  | nil => rfl
  | cons i _ ih =>
    rw [emit, run, step_erase]
    exact ih _

end WordVM
