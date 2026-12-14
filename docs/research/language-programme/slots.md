# Which replacements does this program need?

The [global rule](bindings.md) can reject a replacement that works in
a particular program. In the two-slot language, blue supplies a value
to a binder. The body uses two freshly bound slots and the free red
variable. It may use a computation for red.

[Give the author a choice](../../../experiments/expressions/bindings/trial.forms).
Replace red by the whole program, a computation. Leave blue as a
variable. The checker accepts. Now replace blue by the computation
too. It reports blue, with a value required. The author checks the
answers, supplies evidence of the source shape, and proves the
interpretation equation for the successful replacement and every
environment. No syntax or solver change is needed.

## An exact local criterion

Label each argument position by its requirement. Start the expression
at the requested root status. On reaching an operation, visit its
children in argument order using their own labels. On reaching a
variable, emit its name and the current label. Drop the variables
bound by the operation on returning to the parent. The resulting
[list of occurrences](../../../SquareKit/DependentTheoryMaps/Positions.lean)
retains order and duplicates. It needs neither a list of all possible
names nor equality on names.

For any requested root status, the [substitution
theorem](../../../SquareKit/DependentTheoryMaps/SlotRequirements.lean)
says that the substituted expression is admissible exactly when

* the original expression is admissible at that status, and
* for each emitted pair the replacement of that variable is
  admissible at the emitted status.

At a fresh slot, lifting the substitution returns a variable. At an
old slot it renames the replacement into the larger scope. Renaming
preserves and reflects admissibility. These facts justify dropping
the fresh variables and testing the original replacements, even
beneath several extensions of the context. The first condition matters.
There is a [bad closed shape](../../../experiments/expressions/bindings/Compare.lean)
with no occurrences to test, and every substitution leaves it invalid.
Its raw evaluation still obeys the substitution law.

The theorem works for any labels with an interpretation as the
propositions required at the argument positions. For Boolean labels,
assuming equality on names, a single lookup collapses repeated
occurrences to the following three possibilities.

| Occurrences of a name | Permitted replacements |
| --- | --- |
| None | Any expression, including one with an invalid shape |
| Ordinary positions only | Any admissible program |
| At least one value position | Any value |

The table is exact. Fix an admissible source, replace only that name
and leave every other variable intact. The new program is admissible
if and only if the replacement satisfies the indicated row. This
gives the weakest condition on each replacement. There need not
be three distinct sets of replacements in every grammar.

## Composition and failures

For two stages of substitution, expand the first list by replacing
each occurrence with the list of its replacement, starting at the
status of that occurrence. The result equals the list for the
intermediate term including order and multiplicity. The final shape
passes exactly when the original shape passes, the first substitution
meets its list and the second meets this expanded list. If a first
replacement introduces two new free occurrences, both survive even
where a subsequent lookup would combine their demands.

The [author library](../../../Examples/SlotLibrary.lean) uses the
existing Boolean test on replacements and returns the first failure
in list order. Its theorem characterizes the result by a prefix of
passing occurrences followed by the failed test. This requires no
comparison of names. The separate source check is still required.
The report names the variable and gives the requested status.
It does not return a path to the occurrence.
[Shared checks](diagnostics.md) add the original free-occurrence ordinal
and show which requests can be dropped safely.

[Controls](../../../experiments/expressions/bindings/Details.lean)
check a repeated use of red in ordinary and value positions. The
first use accepts the computation, the second rejects it. An
inadmissible replacement for the absent blue variable is harmless.
Changing the free occurrence of red to the first bound slot removes
a real conflict and changes the meaning on the identity environment.
The independent [scope checks](bindings.md) are therefore important.

The list records syntactic uses. It cannot tell how many times a
machine evaluates an expression. No numeric grades or ownership
permissions follow from these checks. Running a test at every
occurrence can inspect a replacement repeatedly. The lookup theorem
justifies grouping by variable for acceptance, but reporting the
first failure also depends on occurrence order.
For example, red ordinary, blue value, red value fails first at blue
when both names receive nonvalue computations. Combining the two red
requirements at the front instead fails first at red.
[#994](https://github.com/VladimirMarko/conaled/issues/994) tracks
sharing checks without changing the diagnostic.

## Replay

Run from the repository root in the development shell.

```bash
bash experiments/expressions/bindings/slots.sh
```

The final three results are the list `[(false,false),(false,true)]`,
the conflict `some (false,true)` and the successful result `none` on
the earlier program. Here false names red and also encodes an ordinary
position. Inspect the emitted inputs, terms and proof logs in the
reported directory. The proofs check the generated declarations.
Inspect the correspondence to the source separately, and account
for the unverified reader and runtime when using the printed answers.
