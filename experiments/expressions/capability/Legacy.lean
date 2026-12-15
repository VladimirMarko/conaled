import Lower
import Applications.Stack.Representation
import Point

namespace Capability
open AuthorText SquareKit SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation
variable {S : Type} {n : S → Nat}

/-- Restrict each extended algebra to its binary primitive. -/
def forget : Provider (FiniteTheory.Op binarySig) (Target n) :=
  fun A g => binaryMeaning A (fun x y => g .join (x,y))

theorem coherent : Coherent (forget (n := n)) := by
  intro A B g h k rel a b p x
  cases p with
  | call i hi =>
    have w : i = named 0 twoInputs := List.mem_singleton.mp hi
    subst i
    exact rel .join x

theorem unchanged {A : Type} (d : Ops n A) (f : A → A → A) (c : BinaryCode)
    (x y : A) (s : Tail) (z : StackMachine.Stack A s) :
    StackMachine.run (supply f d)
      ((StackMachine.interpreted (image forget) (supply f d) c).code s)
      (((),x,y),z) = binaryRun A f s c x y z := by
  rw [run_image forget coherent, SquareKit.Author.executes]
  rfl

theorem missing (i : S) (nullary : n i = 0) :
    ¬ Nonempty (Interpretation (Target n) (FiniteTheory.Op binarySig)) := by
  rintro ⟨m⟩
  have p := m (.call i)
  rw [nullary] at p
  exact MissingPoint.no_image ⟨p⟩

theorem no_provider (i : S) (nullary : n i = 0) :
    ¬ Nonempty (Provider (Target n) (FiniteTheory.Op binarySig)) := by
  rintro ⟨d⟩
  exact missing i nullary ⟨image d⟩

example : ¬ Nonempty (Provider (Target user_zero) (FiniteTheory.Op binarySig)) :=
  no_provider (n := user_zero) (firstSlot nilIndex) rfl

end Capability
