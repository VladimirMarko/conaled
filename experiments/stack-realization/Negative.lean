import Examples.StackRealization
import Examples.ExecutableRealization
open SquareKit.ExecutableRealization SquareKit.ExecutableRealization.Examples
open StackMachine StackMachine.RealizationExamples

/-- error: failed to compile definition: it depends on 'Erased.out', which recovers the value of an erased variable. An erased variable's value is available in specifications such as `invariant` clauses and `assert`s, but not in compiled code. Consider marking the definition as 'noncomputable'. -/
#guard_msgs in
def badMiddle (n : Nat) : Nat := upper.model.out.spec n

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'opaqueDecoder', which is 'noncomputable' -/
#guard_msgs in
def badDecode := vertical opaqueDecoder opaqueDecoder
  (identity exactNat) (Erased.mk decoderSquare)
  (by intro x; simp [identity, retain, decoderSquare, Squares.identity])

/-- error: failed to compile definition: it depends on 'Erased.out', which recovers the value of an erased variable. An erased variable's value is available in specifications such as `invariant` clauses and `assert`s, but not in compiled code. Consider marking the definition as 'noncomputable'. -/
#guard_msgs in
def badStackRecover (s : List FirstOrderCompiler.Ty) := program.model.out.code s

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'mathematical', which is 'noncomputable' -/
#guard_msgs in
def badStackInterpreter (n : Nat) : Nat :=
  (run mathematical (program.value []) (((), n), ())).1

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'mathematical', which is 'noncomputable' -/
#guard_msgs in
def badIndexedStack := IndexedCode.comp indexedPrimitive indexedPrimitive
