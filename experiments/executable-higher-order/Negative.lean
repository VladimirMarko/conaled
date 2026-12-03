import Examples.ExecutableHigherOrder
open CategoricalCompiler Squares SquareKit Examples.ExecutableHigherOrder

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'meaning', which is 'noncomputable' -/
#guard_msgs in
def badOriginal (n : Nat) :=
  (compile (SquareCompiler.target base originalPrimitives) lambdaExample).impl ((), (n, false))

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'ExecutableFunction.Function.recover', which is 'noncomputable' -/
#guard_msgs in
def badRecovery (f : ExecutableFunction.Function base base) : FunctionRep base base := f.recover

/-- error: failed to compile definition: it depends on 'Erased.out', which recovers the value of an erased variable. An erased variable's value is available in specifications such as `invariant` clauses and `assert`s, but not in compiled code. Consider marking the definition as 'noncomputable'. -/
#guard_msgs in
def badSemantic (f : ExecutableFunction.Function base base) (n : Nat) : Nat := f.spec.out n

/-- error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'chosen', which is 'noncomputable' -/
#guard_msgs in
def badNested (n : Nat) : FunctionRep base base :=
  ⟨(fun x : Nat × Bool => (n + x.1, false), fun x : Nat => chosen (n + x)),
    fun x => (chosen_eq (n + x.1)).symm⟩
