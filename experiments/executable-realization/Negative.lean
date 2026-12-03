import Examples
open ExecutableRealization ExecutableRealization.Examples

/-- error: failed to compile definition: it depends on 'Erased.out', which recovers the value of an erased variable. An erased variable's value is available in specifications such as `invariant` clauses and `assert`s, but not in compiled code. Consider marking the definition as 'noncomputable'. -/
#guard_msgs in
def badMiddle (n : Nat) : Nat := upper.model.out.spec n

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'incrementModel', which is 'noncomputable' -/
#guard_msgs in
def badRetain : Top exactNat exactNat := retain incrementModel

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'incrementModel', which is 'noncomputable' -/
#guard_msgs in
def badIndexed := Indexed.horizontal indexedIncrement indexedIncrement

-- Retaining the semantic function inside FunctionRep survives outer erasure.
/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'originalClosure', which is 'noncomputable' -/
#guard_msgs in
def badHigher : Top exactNat (Squares.exponential exactNat exactNat) where
  model := Erased.mk (Squares.curry (Squares.compose incrementModel
    (Squares.second exactNat exactNat)))
  value := fun _ => originalClosure
  correct := by
    funext x
    simp [originalClosure, incrementModel, Squares.curry, Squares.compose, Squares.second,
      Squares.FunctionRep]
