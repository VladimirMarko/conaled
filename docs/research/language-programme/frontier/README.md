# Which changes affect a displayed answer?

The [materialized receipt](../materialize.md) proves that the selected
program preserves the supplied stack. Its [last example](../../../../experiments/expressions/correspondence/Client.lean)
passes a stack made by another function. Changing that function can
change what we see even if the receipt still checks.

[Issue #1032](https://github.com/VladimirMarko/conaled/issues/1032)
uses one request to separate the obligations. Supply the words 0 and
1, and ask to retain 11. The expected first result is 01001. The
expected stack is the literal pair of 11 and unit, specified independently
of the supplier.

**Check the supplier equation for the requested inputs.** Add structural
comparison when the caller also wants to know which logical declarations
changed. Test runtime behavior independently when that observation matters.

## The smallest behavioral obligation

For any stack supplier and word w, [`criterion`](../../../../experiments/expressions/frontier/Call.lean)
shows the requested pair is obtained exactly when the supplier returns
(w, unit) at w. Sufficiency uses the installed result for arbitrary
tails. Necessity projects the second component. The first component
alone requires no supplier equation. The theorem `restricted` applies
this criterion to the range of any argument map.

Reversal behind two wrappers passes 11 and fails 10. Appending empty
satisfies the criterion for every word by a propositional equality.
Checking an open equation by conversion alone would lose that proof
route. All these theorems concern the actual named runner. No inference
from record equality to evaluation of arbitrary Lean expressions is needed.

## Exact logical records

[Capture](../../../../experiments/expressions/frontier/Load.lean)
starts at `SquareKit.Author.pushTail`, the function named by the
caller. Starting at the runner alone would miss it. An independent
reference installation uses the identity payload behind two helpers.
Each live installation builds the same authored project against its
own library. The producer proposes records using the existing graph
traversal's dependencies plus mutual groups. The host limits the
queue to 512 removals and rejects exhaustion. Neither the traversal
nor its completeness is assumed by the following proof.

[The checker](../../../../experiments/expressions/frontier/Frontier.lean)
requires every root to occur in the proposed list. At each listed
key it checks the reference name, admissibility, exact equality of
the two records and coverage of every outgoing edge. A client may
name endpoints at which traversal stops. **The supplier comparison
uses an empty endpoint list.** Names are resolved by first lookup.
Extra listed keys are checked too. Success proves coverage, without
claiming minimality or uniqueness of the proposed list.

* The scan visits types and bodies, including proofs, projection names,
  all members of a mutual definition group, constructors, parent
  inductives and recursor rule bodies and constructor names. The
  [equality theorem](../../../../SquareKit/Internal/GraphArtifactEquality.lean)
  covers the remaining fields, including binder labels, level parameters,
  universe arguments, reduction hints and safety flags.
* The admissible records are safe definitions, theorems, inductives,
  constructors and recursors. Only declared universe parameters and
  closed level constructors are allowed. Free variables, metavariables,
  metadata, unsafe declarations, partial definitions, opaque constants,
  quotient primitives and axioms fall outside this check. Capture
  rejects unsupported record kinds. [Diagnostics](../../../../experiments/expressions/frontier/Explain.lean)
  distinguish absent lookups, unsupported or miskeyed reference records,
  differences and omitted dependencies. An unsupported replacement
  for a supported reference also counts as a difference.
* Induction along finite paths proves agreement on every reachable
  record, including in cyclic graphs. Exact equality transfers outgoing
  edges, giving equality of reachability in both directions. This
  argument tolerates inductive cycles. It does no typechecking of
  its own and gives no permission to execute arbitrary proposals.

[The comparison](../../../../experiments/expressions/frontier/Compare.lean)
checks that the two extra captures agree at their root with the
corresponding lookups of the original source checker. Its `reuse`
theorem combines the two finite visibility arguments. Preserving the
source lookups preserves source validation. Preserving the list of
dependency lookups preserves the structural verdict.
[The second consumer](../../../../experiments/expressions/frontier/Reuse.lean)
gets both results and a separate theorem about the displayed pair.

## What the controls distinguish

The [replay](../../../../experiments/expressions/frontier/replay.sh)
inserts the call chain `pushTail → outerTail → innerTail → payload`.
It rebuilds WordLibrary, ScopeLibrary and ExpressionLibrary for each
variant. The independently compiled reference supplies the original
source table and the proposed graph. The expected program and the
source file stay fixed.

| Change relative to identity | Source check | Structural comparison | Kernel result |
|---|---|---|---|
| Add an unused Lean import | Pass | Pass | Retains every word |
| Return empty in the payload | Pass | First difference at payload | Loses 11 |
| Rename the payload binder | Pass | First difference at payload | Retains every word |
| Apply `id` in the payload | Fails at pushTail | First difference at pushTail | Supplier still returns its input by conversion |

[The last control](../../../../experiments/expressions/frontier/Hint.lean)
checks that the wrapper records differ only in reduction hints. This
is a real source-check failure because that checker pins the imported
definition. An import outside the source's queries has a different
contract from a name explicitly listed in a forms `use`.

The [proof control](../../../../experiments/expressions/frontier/proof.sh)
replaces one reflexive witness with a chain of two. Lean accepts the
alternative and proof irrelevance identifies the proofs. Against
the selected original input, the first difference is `reads`.
A set of referenced names would lose repetition and position.
Explicit authored proofs retain the ordered expression comparison
of the source reader. Imported theorems there require an interface.
Inside the supplier graph, the checker would compare proof bodies too.
The experiment does not expand extracted helper proofs.

Finally, two builds of [Runtime](../../../../experiments/expressions/frontier/Runtime.lean)
differ by an `implemented_by` attribute. Both prove the literal pair.
The printed quotations for the three supplier declarations compare
byte for byte. One `#eval` retains 11 and the other returns empty.
The two directories use the same module name since changing it can
change generated binder labels. This control observes printed quotations
and interpreter output. It certifies neither native executable identity
nor host implementations. The graph claim concerns the selected fields
of Lean's logical records. Compiler attributes, external primitives,
artifact selection, quotation, trusted imports and association of the
loaded modules with the intended source remain separate obligations.

## Replay

Start in the development environment at the repository root.
Use the fresh evidence directories printed by the first two commands
as `M` and `F`, respectively.

```sh
bash experiments/expressions/materialize/replay.sh
bash experiments/expressions/frontier/replay.sh "$M"
bash experiments/expressions/frontier/proof.sh "$M" "$F"
```

Keep ordinary execution available separately through the
[scope project](../scopes.md). The frontier trial consumes the
materialized project's explicit output and needs no runtime override
for ordinary execution. The [brief](brief.md) and independent
[semantic](semantic.md), [records](records.md) and
[alternatives](alternatives.md) assessments document the preliminary
pilots. The larger graphs in the records assessment are exploratory.

## Measured work

One warm rehearsal used Lean 4.35.0 with one thread per invocation.
Elapsed times include startup and imports. Type checking is Lean's
profiler total per module, a component of that work. Object sizes are
bytes on disk for the module alone. Base and Live include the original
source records as well as the 43 supplier records per side.

| Module | Elapsed seconds | Type checking ms | Object bytes |
|---|---:|---:|---:|
| Reference Base | 1.226 | 4.47 | 257344 |
| Matching Live | 1.218 | 7.95 | 631328 |
| Compare | 1.447 | 90.5 | 31136 |
| Accept, including controls | 1.815 | 581 | 11264 |
| Reject changed payload | 1.639 | 480 | 18672 |
| Reject renamed binder | 1.678 | 489 | 13184 |
| Hint | 1.284 | 68.7 | 36912 |
| Reuse | 1.193 | 0.135 | 11536 |

The individual successful graph theorem took 495 ms of type checking.
The first difference in the changed case was at index 42 counting
from zero, costing 479 ms for the mismatch theorem. The hint mismatch
at index zero took 41.9 ms. The generic rejection lemma made the
next proof from the saved mismatch cost under 0.1 ms. An earlier direct
rewrite had checked the concrete scan again, taking about 450 ms.
The list representation performs repeated linear searches. This is
a small example, with no claim of sublinear checking. Each replay
retains profiler logs for the individual modules. Costs exclude
rebuilding upstream artifacts, independent ordinary replay, the
separate crossed proof, and the exhaustive audit.
