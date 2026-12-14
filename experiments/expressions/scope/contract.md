# Contract assessment for #1008

**Retain the two folds. Check what append means before freezing support.**
At `658ab576`, the author can choose each child's binders and interpret
its body as a function of fresh values (`Examples/BindingLibrary.lean:14–28,50–71`).
This permits a single symbolic translation of an open term. The stack
compiler already preserves every typed tail. The missing connection is
between the two folds.

## Target boundary

If append means concatenation of two computed words, `Build` cannot
implement it at the proposed input pair. Its only primitive appends one
literal bit (`Examples/WordLibrary.lean:32–46`,
`Applications/Stack/WordCode.lean:7–23`). By induction on
`FirstOrder.lean:42–65`, each ground component of an open result selects
one input and adds a fixed suffix. Products carry two such descriptions,
projections select one and a let extends the description environment.
On two empty inputs the suffix for concatenation would have to be empty.
Either selection then fails when only the other input is nonempty.

Reuse `Body`, `firstArg`, `secondArg` and `binaryCall` for a singleton
binary signature (`Examples/AssignmentLibrary.lean:40–52`). The syntax
admits words. The exported table runner restricts values to finite points.
Expose evaluation and execution with a supplied binary meaning on an
arbitrary small carrier, specializing to `appendWord` in the project.
Charge list concatenation as a runtime primitive. If literal extension is
the entire promised operation, retain `Build` and document its narrower
observation.

## Proof obligation

For fixed runtime pair d, relate symbolic term c to word w by
`eval c ((), d) = w`. Prove once for arbitrary carriers, relation and
variable type that related environments give related folds whenever
each operation preserves related children. At child i quantify over
**every pair of pointwise related assignments to its fresh slots**.
Induct on the raw tree, extending each environment by sum elimination
(`SquareKit/DependentContextualSemantics.lean:17–19`). The author proves
append by congruence and binding by feeding the related first results
to the body hypothesis. The existing substitution law acts within one
algebra. It supplies no comparison between these algebras.

Initialize symbolic slots with projections independently of d. Compose
the fold result with `StackMachine.compile_correct`
(`Applications/Stack/Machine.lean:173–190`) to recover the direct word
and unchanged tail for every source tree, pair and typed tail.
Inlining can duplicate or discard work. This equality promises neither
sharing nor source recovery.

## Discriminating check

Independently check the named raw tree and derive the run of
`let z = x ++ y in z ++ x` as `((x ++ y) ++ x, tail)` through that theorem.
With x = 0 and y = 11 expect 0110. Capturing the older x gives 011011
and reversing the final append gives 0011. Two mistaken folds could
agree. Compare the emitted definitions and selected proof references too
(`scripts/forms.py:82–106`, `once.md:69–73`). The reader remains outside
the proof.

Independent source inspection and paper argument only. No build, replay,
other reports or held-out change. The proposed adapter and induction
were not typechecked.
