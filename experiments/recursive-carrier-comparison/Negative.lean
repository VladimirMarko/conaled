import Examples.RecursiveCarrierComparison

open CategoricalCompiler Squares SquareKit
open RecursiveCarrierComparison Examples.RecursiveCarrierComparison

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'transport', which is 'noncomputable' -/
#guard_msgs in
def badAutomaticInspector (f : ExecutableFunction.Function OffImage.base OffImage.base) :=
  (transport (SquareCompiler.primitiveSquare OffImage.inspector .inspect)).impl f

/-- error: failed to compile definition: it depends on 'Erased.out', which recovers the value of an erased variable. An erased variable's value is available in specifications such as `invariant` clauses and `assert`s, but not in compiled code. Consider marking the definition as 'noncomputable'. -/
#guard_msgs in
def badSemanticInspection (f : ExecutableFunction.Function OffImage.base OffImage.base) :
    Nat × Bool :=
  (f.spec.out 1, false)

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'backward', which is 'noncomputable' -/
#guard_msgs in
def badRecursiveRecovery
    (f : (New.encoding OffImage.base (.arr (.arr .base .base) (.arr .base .base))).R) :=
  backward OffImage.base (.arr (.arr .base .base) (.arr .base .base)) f
